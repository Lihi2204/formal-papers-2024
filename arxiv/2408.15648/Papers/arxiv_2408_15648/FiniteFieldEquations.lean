module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Polynomial Equations over Finite Fields and Multivariate Hensel Lifting

Formalizes Warning's divisibility theorem, Warning's `q^{n - D}` lower bound for nonempty
hypersurfaces of degree `D < n` over finite fields, the Ore–Schwartz–Zippel `D q^{n - 1}` upper
bound, and multivariate Hensel lifting modulo `p^k` over `ℤ_p` and `ℤ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.warning_dvd_card_solutions`,
  `Papers.arxiv_2408_15648.warning_dvd_natCard_solutions`: `p` divides the root count when
  `h.totalDegree < n`.
* `Papers.arxiv_2408_15648.warning_card_solutions_ge`,
  `Papers.arxiv_2408_15648.warning_natCard_solutions_ge`: a polynomial of total degree `D < n`
  with a root over `F` (`|F| = q`) has at least `q^{n - D}` roots in `F^n`.
* `Papers.arxiv_2408_15648.card_solutions_le_totalDegree_mul_pow`,
  `Papers.arxiv_2408_15648.natCard_solutions_le_totalDegree_mul_pow`: a nonzero polynomial of
  total degree `D` over `F` (`|F| = q`) has at most `D q^{n - 1}` roots in `F^n`.
* `Papers.arxiv_2408_15648.natCard_hensel_lifts_padicInt`,
  `Papers.arxiv_2408_15648.natCard_hensel_lifts_int`,
  `Papers.arxiv_2408_15648.existsUnique_hensel_lift_univariate_int`: a smooth mod-`p` zero lifts
  to `p^{(n - 1)(k - 1)}` zeros modulo `p^k` (`k ≥ 1`), and uniquely when `n = 1`.

## Source correspondence

* `arXiv:2408.15648v5`, Section 4.2 (`v5_Submitted.tex:714-735`) and Section 4.3
  (`v5_Submitted.tex:865-881, 930, 986`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Finset

/-! ### 1. Warning's divisibility theorem -/

/-- If `h ∈ F[x₁, …, x_n]` over a finite field `F` of characteristic `p` has total degree strictly
less than `n`, then `p` divides `Fintype.card {α : Fin n → F // h(α) = 0}`
(`v5_Submitted.tex:714-719`). -/
theorem warning_dvd_card_solutions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [CharP F p] {h : MvPolynomial (Fin n) F} (hdeg : h.totalDegree < n) :
    p ∣ Fintype.card {α : Fin n → F // MvPolynomial.eval α h = 0} :=
  char_dvd_card_solutions p (by simpa using hdeg)

/-- `Nat.card` version of Warning's divisibility theorem over a finite field `F` of
characteristic `p` (`v5_Submitted.tex:714-719`). -/
theorem warning_dvd_natCard_solutions {F : Type*} [Field F] [Finite F]
    {p n : ℕ} [CharP F p] {h : MvPolynomial (Fin n) F} (hdeg : h.totalDegree < n) :
    p ∣ Nat.card {α : Fin n → F // MvPolynomial.eval α h = 0} := by
  classical
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card]
  exact warning_dvd_card_solutions hdeg

/-! ### 2. Warning's lower bound `N ≥ q^{n - D}` -/

private noncomputable def affPullback {R : Type*} [CommSemiring R] {r n : ℕ}
    (a : Fin n → R) (f : (Fin r → R) →ₗ[R] (Fin n → R))
    (h : MvPolynomial (Fin n) R) : MvPolynomial (Fin r) R :=
  MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C (a i) +
    ∑ j : Fin r, MvPolynomial.C (f (Pi.single j 1) i) * MvPolynomial.X j) h

private lemma eval_affPullback {R : Type*} [CommSemiring R] {r n : ℕ}
    (a : Fin n → R) (f : (Fin r → R) →ₗ[R] (Fin n → R))
    (h : MvPolynomial (Fin n) R) (y : Fin r → R) :
    MvPolynomial.eval y (affPullback a f h) = MvPolynomial.eval (a + f y) h := by
  unfold affPullback
  change ((MvPolynomial.aeval y).comp (MvPolynomial.aeval _)) h = MvPolynomial.aeval (a + f y) h
  congr 1; ext i
  simp only [AlgHom.comp_apply, map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, map_sum, map_mul, MvPolynomial.aeval_X, Pi.add_apply]
  have hy : y = ∑ j : Fin r, y j • Pi.single j (1 : R) := by ext k; simp [Pi.single_apply]
  congr 1; conv_rhs => rw [hy, map_sum]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [f.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma totalDegree_affPullback_le {R : Type*} [CommSemiring R] [Nontrivial R] {r n : ℕ}
    (a : Fin n → R) (f : (Fin r → R) →ₗ[R] (Fin n → R)) (h : MvPolynomial (Fin n) R) :
    (affPullback a f h).totalDegree ≤ h.totalDegree := by
  unfold affPullback
  have hg (i : Fin n) :
      (MvPolynomial.C (a i) +
        ∑ j : Fin r, MvPolynomial.C (f (Pi.single j 1) i) * MvPolynomial.X j).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  conv_lhs => rw [h.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ ?_).trans (MvPolynomial.le_totalDegree hs))
  exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hg i)).trans (by simp))

private lemma natDegree_X_sub_one_pow_sub_X_pow_le {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X - 1 : Polynomial F) ^ m - Polynomial.X ^ m).natDegree ≤ m - 1 := by
  have hm1 : (Polynomial.X - 1 : Polynomial F).Monic := Polynomial.monic_X_sub_C 1
  have hpow1 : ((Polynomial.X - 1 : Polynomial F) ^ m).Monic := hm1.pow m
  have hd1 : (Polynomial.X - 1 : Polynomial F).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : F)
  have hdeg1 : ((Polynomial.X - 1 : Polynomial F) ^ m).natDegree = m := by
    rw [hm1.natDegree_pow, hd1, mul_one]
  have hpow2 : (Polynomial.X ^ m : Polynomial F).Monic := Polynomial.monic_X.pow m
  have hdeg2 : (Polynomial.X ^ m : Polynomial F).natDegree = m := Polynomial.natDegree_X_pow m
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hlt
  · have hc1 := hpow1.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg1] at hc1
    have hc2 := hpow2.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg2] at hc2
    rw [hc1, hc2, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg1.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg2.trans_lt hlt), sub_self]

private lemma card_slice_eq_pullback {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n D : ℕ} (h : MvPolynomial (Fin n) F) (W : Submodule F (Fin n → F)) [DecidablePred (· ∈ W)]
    (e : (Fin D → F) ≃ₗ[F] W) (c : Fin n → F) :
    #{x : Fin n → F | MvPolynomial.eval x h = 0 ∧ x - c ∈ W} =
      #{y : Fin D → F | MvPolynomial.eval (c + (e y : Fin n → F)) h = 0} := by
  symm
  refine Finset.card_bij (fun y _ ↦ c + (e y : Fin n → F))
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact ⟨hy, by simp⟩)
    (fun y₁ _ y₂ _ h12 ↦ e.injective (Subtype.ext (add_left_cancel h12))) fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨e.symm ⟨x - c, hx.2⟩, ?_, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.apply_symm_apply]
  simpa [add_sub_cancel] using hx.1

private lemma sum_indicator_slice_eq_cast_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n D : ℕ} (h : MvPolynomial (Fin n) F) (W : Submodule F (Fin n → F)) [DecidablePred (· ∈ W)]
    (e : (Fin D → F) ≃ₗ[F] W) (c : Fin n → F) :
    (∑ y : Fin D → F,
        (1 - MvPolynomial.eval (c + (e y : Fin n → F)) h ^ (Fintype.card F - 1))) =
      (#{x : Fin n → F | MvPolynomial.eval x h = 0 ∧ x - c ∈ W} : F) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [card_slice_eq_pullback h W e c]
  have hterm (y : Fin D → F) :
      (1 - MvPolynomial.eval (c + (e y : Fin n → F)) h ^ (Fintype.card F - 1)) =
        if MvPolynomial.eval (c + (e y : Fin n → F)) h = 0 then (1 : F) else 0 := by
    split_ifs with hz
    · rw [hz, zero_pow (by omega), sub_zero]
    · rw [FiniteField.pow_card_sub_one_eq_one _ hz, sub_self]
  simp [hterm, Finset.sum_boole]

private lemma slice_nonempty_of_finrank_eq_totalDegree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p n : ℕ} [CharP F p] {h : MvPolynomial (Fin n) F}
    {W : Submodule F (Fin n → F)} [DecidablePred (· ∈ W)]
    (hW : Module.finrank F W = h.totalDegree) {a₀ : Fin n → F}
    (ha₀ : ¬ p ∣ #{x : Fin n → F | MvPolynomial.eval x h = 0 ∧ x - a₀ ∈ W}) (a : Fin n → F) :
    ({x : Fin n → F | MvPolynomial.eval x h = 0 ∧ x - a ∈ W} : Finset (Fin n → F)).Nonempty := by
  set q := Fintype.card F; have hq : 1 < q := Fintype.one_lt_card; set D := h.totalDegree
  let e : (Fin D → F) ≃ₗ[F] W := (LinearEquiv.ofFinrankEq W (Fin D → F) (by simp [hW, D])).symm
  let b : Fin n → F := a - a₀
  let f : (Fin (D + 1) → F) →ₗ[F] (Fin n → F) :=
    W.subtype.comp (e.toLinearMap.comp (LinearMap.funLeft F F Fin.castSucc)) +
      (LinearMap.proj (R := F) (Fin.last D)).smulRight b
  let g : MvPolynomial (Fin (D + 1)) F := affPullback a₀ f h
  let uPoly : Polynomial F := (Polynomial.X - 1) ^ (q - 1) - Polynomial.X ^ (q - 1)
  let U : MvPolynomial (Fin (D + 1)) F := Polynomial.aeval (MvPolynomial.X (Fin.last D)) uPoly
  let P_ind : MvPolynomial (Fin (D + 1)) F := U * (1 - g ^ (q - 1))
  have hU_deg : U.totalDegree ≤ q - 2 := by
    have hle : U.totalDegree ≤ uPoly.natDegree := by
      dsimp only [U]; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      exact MvPolynomial.totalDegree_finsetSum_le fun i hi ↦
        (MvPolynomial.totalDegree_mul _ _).trans
          (by simpa using Polynomial.le_natDegree_of_mem_supp i hi)
    exact (hle.trans (natDegree_X_sub_one_pow_sub_X_pow_le (F := F) (m := q - 1) (by omega))).trans
      (by omega)
  have h1g_deg : (1 - g ^ (q - 1)).totalDegree ≤ (q - 1) * D := by
    rw [sub_eq_add_neg, ← neg_one_smul F (g ^ (q - 1))]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (totalDegree_affPullback_le a₀ f h)))))
  have hP_deg : P_ind.totalDegree < (q - 1) * Fintype.card (Fin (D + 1)) := by
    refine ((MvPolynomial.totalDegree_mul U (1 - g ^ (q - 1))).trans
      (add_le_add hU_deg h1g_deg)).trans_lt ?_
    rw [Fintype.card_fin, mul_add, mul_one]; omega
  have hsum0 := MvPolynomial.sum_eval_eq_zero P_ind hP_deg
  let snocEq : (Fin D → F) × F ≃ (Fin (D + 1) → F) :=
    { toFun := fun yt ↦ Fin.snoc yt.1 yt.2, invFun := fun z ↦ (Fin.init z, z (Fin.last D))
      left_inv := fun ⟨y, t⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := Fin.snoc_init_self }
  rw [← Equiv.sum_comp snocEq, Fintype.sum_prod_type_right] at hsum0
  have heval_snoc (t : F) (y : Fin D → F) : MvPolynomial.eval (snocEq (y, t)) P_ind =
      ((t - 1) ^ (q - 1) - t ^ (q - 1)) *
        (1 - MvPolynomial.eval (a₀ + (e y : Fin n → F) + t • b) h ^ (q - 1)) := by
    have hf_snoc : a₀ + f (snocEq (y, t)) = a₀ + (e y : Fin n → F) + t • b := by
      have hfl : LinearMap.funLeft F F Fin.castSucc (snocEq (y, t)) = y := by
        ext i; simp [snocEq, LinearMap.funLeft_apply]
      dsimp [f]; rw [hfl]; simp [snocEq, Fin.snoc_last, add_assoc]
    have hU_eval : MvPolynomial.eval (snocEq (y, t)) U = (t - 1) ^ (q - 1) - t ^ (q - 1) := by
      change (MvPolynomial.aeval (R := F) (snocEq (y, t))).comp
        (Polynomial.aeval (R := F) (MvPolynomial.X (Fin.last D))) uPoly = _
      have hcomp : (MvPolynomial.aeval (R := F) (snocEq (y, t))).comp
          (Polynomial.aeval (R := F) (MvPolynomial.X (Fin.last D))) =
          Polynomial.aeval (R := F) t := by ext; simp [snocEq, Fin.snoc_last]
      rw [hcomp]; simp [uPoly]
    simp [P_ind, hU_eval, g, eval_affPullback, hf_snoc]
  simp_rw [heval_snoc, ← Finset.mul_sum] at hsum0
  rw [Fintype.sum_eq_add (0 : F) (1 : F) zero_ne_one] at hsum0
  · have ht0 : ((0 : F) - 1) ^ (q - 1) - (0 : F) ^ (q - 1) = 1 := by
      rw [zero_sub, FiniteField.pow_card_sub_one_eq_one (-1) (neg_ne_zero.mpr one_ne_zero),
        zero_pow (by omega), sub_zero]
    have ht1 : ((1 : F) - 1) ^ (q - 1) - (1 : F) ^ (q - 1) = -1 := by
      rw [sub_self, zero_pow (by omega), one_pow, zero_sub]
    have ha_eq (y : Fin D → F) : a₀ + (e y : Fin n → F) + (1 : F) • b = a + (e y : Fin n → F) := by
      simp only [one_smul, b]; abel
    simp only [zero_smul, add_zero, ht0, one_mul, ht1, neg_one_mul, ha_eq] at hsum0
    rw [sum_indicator_slice_eq_cast_card h W e a₀,
      sum_indicator_slice_eq_cast_card h W e a, ← sub_eq_add_neg, sub_eq_zero] at hsum0
    have hcast_ne : (#{x : Fin n → F | MvPolynomial.eval x h = 0 ∧ x - a₀ ∈ W} : F) ≠ 0 := by
      rwa [Ne, CharP.cast_eq_zero_iff F p]
    rw [hsum0] at hcast_ne
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ hcast_ne (by simp [h0]))
  · intro t ht
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr ht.2),
      FiniteField.pow_card_sub_one_eq_one _ ht.1, sub_self, zero_mul]

/-- Warning's lower bound: if `h ∈ F[x₁, …, x_n]` over a finite field `F` of cardinality `q` has
total degree `D < n` and admits at least one root in `F^n`, then the number of roots of `h` in
`F^n` is at least `q^{n - D}` (`v5_Submitted.tex:723-728`). -/
theorem warning_card_solutions_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {h : MvPolynomial (Fin n) F} (hdeg : h.totalDegree < n)
    (hne : ∃ α : Fin n → F, MvPolynomial.eval α h = 0) :
    Fintype.card F ^ (n - h.totalDegree) ≤
      Fintype.card {α : Fin n → F // MvPolynomial.eval α h = 0} := by
  classical
  obtain ⟨p, _⟩ := CharP.exists F; have hp : p.Prime := CharP.char_is_prime F p
  set q := Fintype.card F; have hq : 1 < q := Fintype.one_lt_card; set D := h.totalDegree
  let V : Finset (Fin n → F) := {x | MvPolynomial.eval x h = 0}
  rw [Fintype.card_of_subtype V (fun x ↦ by simp [V])]
  let S (W : Submodule F (Fin n → F)) (a : Fin n → F) : Finset (Fin n → F) :=
    {x | MvPolynomial.eval x h = 0 ∧ x - a ∈ W}
  let P (r : ℕ) : Prop :=
    ∃ (W : Submodule F (Fin n → F)) (a : Fin n → F), Module.finrank F W = r ∧ ¬ p ∣ #(S W a)
  have hP0 : P 0 := by
    obtain ⟨α₀, hα₀⟩ := hne; refine ⟨⊥, α₀, finrank_bot F (Fin n → F), ?_⟩
    have hS0 : S ⊥ α₀ = {α₀} := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_bot,
        sub_eq_zero, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ hα₀, hx⟩⟩
    rw [hS0, Finset.card_singleton]; exact hp.not_dvd_one
  have hP_le (r : ℕ) : P r → r ≤ D := by
    rintro ⟨W, a, hr, hndvd⟩; by_contra! hlt
    let e : (Fin r → F) ≃ₗ[F] W := (LinearEquiv.ofFinrankEq W (Fin r → F) (by simp [hr])).symm
    let f : (Fin r → F) →ₗ[F] (Fin n → F) := W.subtype.comp e.toLinearMap
    have hcard : #(S W a) =
        Fintype.card {y : Fin r → F // MvPolynomial.eval y (affPullback a f h) = 0} := by
      rw [card_slice_eq_pullback h W e a]
      simp_rw [show ∀ y : Fin r → F, MvPolynomial.eval (a + (e y : Fin n → F)) h =
        MvPolynomial.eval y (affPullback a f h) from fun y ↦ (eval_affPullback a f h y).symm]
      exact (Fintype.card_of_subtype _ (fun _ ↦ by simp)).symm
    exact hndvd (hcard ▸ warning_dvd_card_solutions (p := p)
      ((totalDegree_affPullback_le a f h).trans_lt hlt))
  let Rset : Finset ℕ := (Finset.range (D + 1)).filter P
  have hR_ne : Rset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, hP0⟩⟩
  set r := Rset.max' hR_ne
  have hr_mem : r ∈ Rset := Finset.max'_mem Rset hR_ne
  have hr_le : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  obtain ⟨W, a₀, hrW, hndvd₀⟩ := (Finset.mem_filter.mp hr_mem).2
  have hnot_succ : ¬ P (r + 1) := fun hPr1 ↦ by
    have := Finset.le_max' Rset (r + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_le (r + 1) hPr1; omega), hPr1⟩)
    omega
  have hcardQ : Fintype.card ((Fin n → F) ⧸ W) = q ^ (n - r) := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hrW] at hsum
    rw [Module.card_eq_pow_finrank (K := F),
      show Module.finrank F ((Fin n → F) ⧸ W) = n - r by omega]
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
  · have hnonempty := slice_nonempty_of_finrank_eq_totalDegree (p := p) (hrW.trans hr_eq) hndvd₀
    have hsurj : (Finset.univ : Finset ((Fin n → F) ⧸ W)) ⊆ V.image W.mkQ := fun u _ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective W u
      obtain ⟨x, hx⟩ := hnonempty a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_image.mpr ⟨x, by simp [V, hx.1], ?_⟩
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx.2
    calc q ^ (n - D) = #(Finset.univ : Finset ((Fin n → F) ⧸ W)) := by
          rw [← hr_eq, Finset.card_univ, hcardQ]
      _ ≤ #(V.image W.mkQ) := Finset.card_le_card hsurj
      _ ≤ #V := Finset.card_image_le
  · let V' : Finset (Fin n → F) := V \ S W a₀
    let U : Finset ((Fin n → F) ⧸ W) := Finset.univ.erase 0
    let Fnz : Finset F := Finset.univ.erase 0
    have hU_sub : U ⊆ V'.biUnion (fun x ↦ Fnz.image (fun d ↦ d • W.mkQ (x - a₀))) := by
      intro u hu; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W u
      have hvW : v ∉ W := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        exact (Finset.mem_erase.mp hu).1
      have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
      let Wu : Submodule F (Fin n → F) := W ⊔ Submodule.span F {v}
      have hinf : W ⊓ Submodule.span F {v} = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz.2
        by_cases hc : c = 0
        · simp [hc]
        · exact False.elim (hvW (by simpa [hc] using W.smul_mem c⁻¹ hz.1))
      have hfinWu : Module.finrank F Wu = r + 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {v})
        rw [hinf, finrank_bot, add_zero, hrW, finrank_span_singleton hv0] at hmod; exact hmod
      have hdvdWu : p ∣ #(S Wu a₀) := by by_contra hnd; exact hnot_succ ⟨Wu, a₀, hfinWu, hnd⟩
      have hsubWu : S W a₀ ⊆ S Wu a₀ := fun x hx ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, Submodule.mem_sup_left hx.2⟩
      have hdiff_ne : (S Wu a₀ \ S W a₀).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact hndvd₀ (Finset.Subset.antisymm he hsubWu ▸ hdvdWu)
      obtain ⟨x, hx⟩ := hdiff_ne
      obtain ⟨hxWu, hxnotW⟩ := Finset.mem_sdiff.mp hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxWu hxnotW
      have hx_not_W : x - a₀ ∉ W := fun hm ↦ hxnotW ⟨hxWu.1, hm⟩
      obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hxWu.2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hmk : W.mkQ (x - a₀) = c • W.mkQ v := by
        rw [← hwz, map_add, map_smul, W.mkQ_apply w,
          (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]
      have hc0 : c ≠ 0 := fun hc ↦ hx_not_W
        (by rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hmk, hc, zero_smul])
      refine Finset.mem_biUnion.mpr ⟨x, by simp [V', V, S, hxWu.1, hx_not_W],
        Finset.mem_image.mpr ⟨c⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hc0, Finset.mem_univ _⟩, ?_⟩⟩
      rw [hmk, inv_smul_smul₀ hc0]
    have hbound1 : q ^ (n - r) - 1 ≤ #V' * (q - 1) :=
      calc q ^ (n - r) - 1
          = #U := by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardQ]
        _ ≤ ∑ x ∈ V', #(Fnz.image fun d ↦ d • W.mkQ (x - a₀)) :=
            (Finset.card_le_card hU_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ V', #Fnz := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = #V' * (q - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ]
    have hSW_pos : 1 ≤ #(S W a₀) := Nat.pos_of_ne_zero fun h0 ↦ hndvd₀ (h0 ▸ dvd_zero p)
    have hSW_sub : S W a₀ ⊆ V := fun x hx ↦ by
      simp only [S, V, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
    have hV_split : #V' + #(S W a₀) = #V := Finset.card_sdiff_add_card_eq_card hSW_sub
    have hqpow_pos : 1 ≤ q ^ (n - r) := Nat.one_le_pow _ _ (by omega)
    have hmul_le : q ^ (n - r - 1) * (q - 1) ≤ #V * (q - 1) :=
      calc q ^ (n - r - 1) * (q - 1)
          ≤ q ^ (n - r - 1) * q := Nat.mul_le_mul_left _ (by omega)
        _ = q ^ (n - r) := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - r)]
        _ ≤ (q ^ (n - r) - 1) + 1 * (q - 1) := by omega
        _ ≤ #V' * (q - 1) + #(S W a₀) * (q - 1) :=
            Nat.add_le_add hbound1 (Nat.mul_le_mul_right _ hSW_pos)
        _ = #V * (q - 1) := by rw [← add_mul, hV_split]
    exact (Nat.pow_le_pow_right (by omega) (by omega : n - D ≤ n - r - 1)).trans
      (Nat.le_of_mul_le_mul_right hmul_le (by omega))

/-- `Nat.card` version of Warning's lower bound `q^{n - D} ≤ N` over a finite field `F`
(`v5_Submitted.tex:723-728`). -/
theorem warning_natCard_solutions_ge {F : Type*} [Field F] [Finite F]
    {n : ℕ} {h : MvPolynomial (Fin n) F} (hdeg : h.totalDegree < n)
    (hne : ∃ α : Fin n → F, MvPolynomial.eval α h = 0) :
    Nat.card F ^ (n - h.totalDegree) ≤
      Nat.card {α : Fin n → F // MvPolynomial.eval α h = 0} := by
  classical
  cases nonempty_fintype F
  simp only [Nat.card_eq_fintype_card]
  exact warning_card_solutions_ge hdeg hne

/-! ### 3. Ore–Schwartz–Zippel upper bound `N ≤ D q^{n - 1}` -/

/-- If `h ∈ F[x₁, …, x_n]` is a nonzero polynomial over a finite field `F` of cardinality `q`, then
the number of solutions `α ∈ F^n` to `h(α) = 0` is at most `h.totalDegree * q^{n - 1}`
(`v5_Submitted.tex:730-735`). -/
theorem card_solutions_le_totalDegree_mul_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {h : MvPolynomial (Fin n) F} (hh : h ≠ 0) :
    Fintype.card {α : Fin n → F // MvPolynomial.eval α h = 0} ≤
      h.totalDegree * Fintype.card F ^ (n - 1) := by
  cases n with
  | zero =>
    have hdeg0 : h.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ ↦ by rw [Subsingleton.elim s 0]; simp)
    have hC : h = MvPolynomial.C (h.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : h.coeff 0 ≠ 0 := fun hc ↦ hh (by rw [hC, hc, map_zero])
    have : IsEmpty {α : Fin 0 → F // MvPolynomial.eval α h = 0} :=
      ⟨fun ⟨α, hα⟩ ↦ hc0 (by rwa [hC, MvPolynomial.eval_C] at hα)⟩
    simp
  | succ m =>
    have hq_pos : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos (α := F)
    have hsz := MvPolynomial.schwartz_zippel_totalDegree hh (Finset.univ : Finset F)
    have hpi : (Fintype.piFinset fun _ : Fin (m + 1) ↦ (Finset.univ : Finset F)) = Finset.univ := by
      ext f; simp
    have hcard_eq : (Finset.univ.filter fun f : Fin (m + 1) → F ↦ MvPolynomial.eval f h = 0).card =
        Fintype.card {α : Fin (m + 1) → F // MvPolynomial.eval α h = 0} :=
      (Fintype.card_of_subtype _ (fun _ ↦ by simp)).symm
    rw [hpi, Finset.card_univ, hcard_eq, div_le_iff₀ (pow_pos hq_pos (m + 1))] at hsz
    have hrhs :
        (h.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ (m + 1) =
          ((h.totalDegree * Fintype.card F ^ m : ℕ) : ℚ≥0) := by
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']; push_cast; ring
    rw [hrhs] at hsz; simpa using Nat.cast_le.mp hsz

/-- `Nat.card` version of the Ore–Schwartz–Zippel upper bound `N ≤ D q^{n - 1}` over a finite
field `F` (`v5_Submitted.tex:730-735`). -/
theorem natCard_solutions_le_totalDegree_mul_pow {F : Type*} [Field F] [Finite F]
    {n : ℕ} {h : MvPolynomial (Fin n) F} (hh : h ≠ 0) :
    Nat.card {α : Fin n → F // MvPolynomial.eval α h = 0} ≤
      h.totalDegree * Nat.card F ^ (n - 1) := by
  classical
  cases nonempty_fintype F
  simp only [Nat.card_eq_fintype_card]
  exact card_solutions_le_totalDegree_mul_pow hh

/-! ### 4. Multivariate Hensel lifting modulo prime powers -/

private theorem eval_add_smul_of_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (H : MvPolynomial (Fin n) R) (b t : Fin n → R) {q : R} (hq : q ^ 2 = 0) :
    MvPolynomial.eval (b + q • t) H =
      MvPolynomial.eval b H +
        q * ∑ j : Fin n, MvPolynomial.eval b (MvPolynomial.pderiv j H) * t j := by
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, add_mul, Finset.sum_add_distrib, mul_add]; ring
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP,
      MvPolynomial.pderiv_mul]
    have hsum :
        (∑ j : Fin n, (MvPolynomial.eval b (MvPolynomial.pderiv j P) * b i +
            MvPolynomial.eval b P *
              MvPolynomial.eval b (MvPolynomial.pderiv j (MvPolynomial.X i))) * t j) =
          b i * (∑ j : Fin n, MvPolynomial.eval b (MvPolynomial.pderiv j P) * t j) +
            MvPolynomial.eval b P * t i := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [show ∀ j, MvPolynomial.eval b (MvPolynomial.pderiv j P) * b i * t j =
            b i * (MvPolynomial.eval b (MvPolynomial.pderiv j P) * t j) from fun _ ↦ by ring,
          ← Finset.mul_sum]
      · have hX (j : Fin n) :
            MvPolynomial.eval b P *
                MvPolynomial.eval b (MvPolynomial.pderiv j (MvPolynomial.X i)) * t j =
              if j = i then MvPolynomial.eval b P * t i else 0 := by
          by_cases hji : j = i
          · subst hji; simp
          · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji)]; simp [hji]
        simp_rw [hX]; simp
    simp only [map_add, map_mul, MvPolynomial.eval_X, hsum]
    linear_combination (∑ j : Fin n, MvPolynomial.eval b (MvPolynomial.pderiv j P) * t j) * t i * hq

private def liftZModCoord {p m : ℕ} (y : ZMod (p ^ m)) (s : ZMod p) : ZMod (p ^ (m + 1)) :=
  ((y.val + p ^ m * s.val : ℕ) : ZMod (p ^ (m + 1)))

private lemma val_liftZModCoord {p m : ℕ} [Fact p.Prime] (y : ZMod (p ^ m)) (s : ZMod p) :
    (liftZModCoord y s).val = y.val + p ^ m * s.val := by
  have hlt : y.val + p ^ m * s.val < p ^ (m + 1) := by
    have hy : y.val < p ^ m := ZMod.val_lt y
    have hmul : p ^ m * (s.val + 1) ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) (ZMod.val_lt s)
    rw [pow_succ]; linarith
  exact ZMod.val_natCast_of_lt hlt

private lemma castHom_liftZModCoord {p m : ℕ} [Fact p.Prime] (y : ZMod (p ^ m)) (s : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (liftZModCoord y s) = y := by
  simp only [liftZModCoord, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, map_add, map_mul, map_pow,
    map_natCast, ZMod.natCast_zmod_val]
  have hp0 : (p : ZMod (p ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp0, zero_mul, add_zero]

private lemma liftZModCoord_injective {p m : ℕ} [Fact p.Prime] (y : ZMod (p ^ m)) :
    Function.Injective (liftZModCoord y) := fun s₁ s₂ h12 ↦ by
  have hp : p.Prime := Fact.out
  have hval := congr_arg ZMod.val h12; rw [val_liftZModCoord, val_liftZModCoord] at hval
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) (add_left_cancel hval))

private lemma exists_liftZModCoord_of_castHom_eq {p m : ℕ} [Fact p.Prime]
    {z : ZMod (p ^ (m + 1))} {y : ZMod (p ^ m)}
    (hzy : ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) z = y) :
    ∃ s : ZMod p, liftZModCoord y s = z := by
  have hy_eq : y = (z.val : ZMod (p ^ m)) := by
    rw [← hzy]; conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  have hy_val : y.val = z.val % p ^ m := by rw [hy_eq, ZMod.val_natCast]
  have hq_lt : z.val / p ^ m < p := Nat.div_lt_of_lt_mul (pow_succ p m ▸ ZMod.val_lt z)
  refine ⟨(z.val / p ^ m : ℕ), ZMod.val_injective (p ^ (m + 1)) ?_⟩
  rw [val_liftZModCoord, hy_val, ZMod.val_natCast_of_lt hq_lt, Nat.mod_add_div]

private lemma card_linear_hyperplane_zmod {p n : ℕ} [Fact p.Prime]
    (c : ZMod p) {d : Fin n → ZMod p} {i : Fin n} (hdi : d i ≠ 0) :
    #(Finset.univ.filter fun t : Fin n → ZMod p ↦ c + ∑ j : Fin n, d j * t j = 0) =
      p ^ (n - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  let L (t : Fin n → ZMod p) : ZMod p := c + ∑ j : Fin n, d j * t j
  let H (y : ZMod p) : Finset (Fin n → ZMod p) := Finset.univ.filter fun t ↦ L t = y
  have hupdate (t : Fin n → ZMod p) (a : ZMod p) :
      L (Function.update t i (t i + a)) = L t + d i * a := by
    dsimp [L]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      ← Finset.add_sum_erase _ (fun j ↦ d j * t j) (Finset.mem_univ i)]
    have heq : (∑ j ∈ Finset.univ.erase i, d j * Function.update t i (t i + a) j) =
        ∑ j ∈ Finset.univ.erase i, d j * t j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq]; ring
  have hcard_eq (y : ZMod p) : #(H y) = #(H 0) := by
    symm
    refine Finset.card_bij (fun t _ ↦ Function.update t i (t i + (d i)⁻¹ * y))
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h12 ↦ ?_) (fun s hs ↦ ?_)
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hupdate, ht, zero_add, mul_inv_cancel_left₀ hdi]
    · ext j; by_cases hj : j = i
      · subst hj; simpa using congr_fun h12 j
      · simpa [hj] using congr_fun h12 j
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Function.update s i (s i + -((d i)⁻¹ * y)), ?_, ?_⟩
      · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hupdate, hs, mul_neg, mul_inv_cancel_left₀ hdi, add_neg_cancel]
      · ext j; by_cases hj : j = i <;> simp [hj]
  have hpart : ∑ y : ZMod p, #(H y) = p ^ n := by
    have hbi : (Finset.univ : Finset (ZMod p)).biUnion H = Finset.univ := by ext t; simp [H]
    have hdisj : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint H :=
      fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun t h₁ h₂ ↦ hne <| by
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact h₁.symm.trans h₂
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  simp_rw [hcard_eq] at hpart
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hpart
  exact Nat.eq_of_mul_eq_mul_left hp.pos
    (by rw [hpart, mul_comm, ← pow_succ, Nat.sub_add_cancel hn_pos])

private lemma card_hensel_step_fiber {p n m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (h : MvPolynomial (Fin n) ℤ_[p]) (α : Fin n → ZMod p) {i₀ : Fin n}
    (hi₀ : MvPolynomial.eval₂ PadicInt.toZMod α (MvPolynomial.pderiv i₀ h) ≠ 0)
    (β : Fin n → ZMod (p ^ m))
    (hβ1 : ∀ j, ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) (β j) = α j)
    (hβ2 : MvPolynomial.eval₂ (PadicInt.toZModPow m) β h = 0) :
    #(Finset.univ.filter fun t : Fin n → ZMod p ↦
        MvPolynomial.eval₂ (PadicInt.toZModPow (m + 1))
          (fun j ↦ liftZModCoord (β j) (t j)) h = 0) = p ^ (n - 1) := by
  have hp : p.Prime := Fact.out
  let π_m := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let π_1 := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  let π'_1 := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)
  have hπ_comp (z : ZMod (p ^ (m + 1))) : π_1 (π_m z) = π'_1 z := by
    rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast, map_natCast]
  have htoZMod_comp : π'_1.comp (PadicInt.toZModPow (m + 1)) = PadicInt.toZMod := by
    ext x; have := PadicInt.cast_toZModPow_eq_toZMod (p := p) (Nat.succ_ne_zero m) x
    simpa only [π'_1, RingHom.comp_apply, ZMod.castHom_apply] using this
  let H : MvPolynomial (Fin n) (ZMod (p ^ (m + 1))) :=
    MvPolynomial.map (PadicInt.toZModPow (m + 1)) h
  let b : Fin n → ZMod (p ^ (m + 1)) := fun j ↦ ((β j).val : ZMod (p ^ (m + 1)))
  have hb_m : (fun j ↦ π_m (b j)) = β := funext fun j ↦ by simp [b, π_m]
  have hb_1 : (fun j ↦ π'_1 (b j)) = α := funext fun j ↦ by rw [← hπ_comp, congr_fun hb_m j, hβ1 j]
  have heval_b_mod : π_m (MvPolynomial.eval b H) = 0 := by
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂,
      PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m), hb_m]; exact hβ2
  obtain ⟨c₀, hE_eq⟩ : p ^ m ∣ (MvPolynomial.eval b H).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π_m, ZMod.natCast_zmod_val]; exact heval_b_mod
  let d : Fin n → ZMod p := fun j ↦ MvPolynomial.eval₂ PadicInt.toZMod α (MvPolynomial.pderiv j h)
  let dVal (j : Fin n) : ℕ := (MvPolynomial.eval b (MvPolynomial.pderiv j H)).val
  have hdVal_cast (j : Fin n) : (dVal j : ZMod p) = d j := by
    rw [← map_natCast π'_1, ZMod.natCast_zmod_val, MvPolynomial.pderiv_map, MvPolynomial.eval_map,
      MvPolynomial.hom_eval₂, htoZMod_comp, hb_1]
  let q : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ m
  have hq_sq : q ^ 2 = 0 := by
    dsimp [q]; rw [← pow_mul, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ (m * 2)) (p ^ (m + 1))).mpr (pow_dvd_pow p (by omega))
  have hiff (t : Fin n → ZMod p) :
      MvPolynomial.eval₂ (PadicInt.toZModPow (m + 1)) (fun j ↦ liftZModCoord (β j) (t j)) h = 0 ↔
        (c₀ : ZMod p) + ∑ j : Fin n, d j * t j = 0 := by
    let tLift : Fin n → ZMod (p ^ (m + 1)) := fun j ↦ ((t j).val : ZMod (p ^ (m + 1)))
    have hlt_eq : (fun j ↦ liftZModCoord (β j) (t j)) = b + q • tLift :=
      funext fun j ↦ by simp [liftZModCoord, b, q, tLift]
    rw [← MvPolynomial.eval_map, hlt_eq, eval_add_smul_of_sq_eq_zero H b tLift hq_sq]
    have hnat_eq :
        MvPolynomial.eval b H +
          q * ∑ j : Fin n, MvPolynomial.eval b (MvPolynomial.pderiv j H) * tLift j =
        ((p ^ m * (c₀ + ∑ j : Fin n, dVal j * (t j).val) : ℕ) : ZMod (p ^ (m + 1))) := by
      have hbH : MvPolynomial.eval b H = ((p ^ m * c₀ : ℕ) : ZMod (p ^ (m + 1))) := by
        rw [← hE_eq]; exact (ZMod.natCast_zmod_val _).symm
      have hdH (j : Fin n) :
          MvPolynomial.eval b (MvPolynomial.pderiv j H) = (dVal j : ZMod (p ^ (m + 1))) :=
        (ZMod.natCast_zmod_val _).symm
      rw [hbH]; simp_rw [hdH]; dsimp [q, tLift]; push_cast; ring
    rw [hnat_eq, ZMod.natCast_eq_zero_iff, pow_succ,
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m), ← ZMod.natCast_eq_zero_iff]
    push_cast; simp_rw [hdVal_cast, ZMod.natCast_zmod_val]
  simp_rw [hiff]
  exact card_linear_hyperplane_zmod (c₀ : ZMod p) hi₀

/-- Multivariate Hensel lifting over `ℤ_p`: if `h ∈ ℤ_p[x₁, …, x_n]` and `α ∈ (ℤ/pℤ)^n` satisfy
`h(α) = 0 mod p` and `(∂h/∂x_i)(α) ≠ 0 mod p` for some `i`, then for every `k ≥ 1` there are
exactly `p^{(n - 1)(k - 1)}` tuples `β ∈ (ℤ/p^kℤ)^n` reducing to `α` modulo `p` and satisfying
`h(β) = 0 mod p^k` (`v5_Submitted.tex:865-881`). -/
theorem natCard_hensel_lifts_padicInt {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (h : MvPolynomial (Fin n) ℤ_[p]) (α : Fin n → ZMod p)
    (hzero : MvPolynomial.eval₂ PadicInt.toZMod α h = 0)
    (hderiv : ∃ i : Fin n, MvPolynomial.eval₂ PadicInt.toZMod α (MvPolynomial.pderiv i h) ≠ 0) :
    Nat.card {β : Fin n → ZMod (p ^ k) |
      (∀ j, ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (β j) = α j) ∧
        MvPolynomial.eval₂ (PadicInt.toZModPow k) β h = 0} =
      p ^ ((n - 1) * (k - 1)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hderiv
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, mul_zero, pow_zero]
    let e₁ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    have hcast₁ (x : ZMod (p ^ 1)) :
        ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x = e₁ x := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
    have hhom₁ :
        (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).comp (PadicInt.toZModPow 1) =
          PadicInt.toZMod := by
      ext x; have := PadicInt.cast_toZModPow_eq_toZMod (p := p) one_ne_zero x
      simpa only [RingHom.comp_apply, ZMod.castHom_apply] using this
    let β₀ : Fin n → ZMod (p ^ 1) := fun j ↦ e₁.symm (α j)
    have hproj (j : Fin n) : ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (β₀ j) = α j := by
      rw [hcast₁, RingEquiv.apply_symm_apply]
    have hβ₀_zero : MvPolynomial.eval₂ (PadicInt.toZModPow 1) β₀ h = 0 := e₁.injective <| by
      rw [map_zero, ← hcast₁,
        MvPolynomial.hom_eval₂ _ _ (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)), hhom₁,
        show (fun i ↦ ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (β₀ i)) = α from
          funext hproj, hzero]
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨β₀, hproj, hβ₀_zero⟩, fun ⟨β, hβ₁, _⟩ ↦ ?_⟩
    ext j; exact e₁.injective (by rw [← hcast₁, hβ₁ j, RingEquiv.apply_symm_apply])
  | succ m hm ih =>
    let π_m := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
    let π_1 := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
    let π'_1 := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)
    have hπ_comp (z : ZMod (p ^ (m + 1))) : π_1 (π_m z) = π'_1 z := by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast, map_natCast]
    let BaseSet : Finset (Fin n → ZMod (p ^ m)) := Finset.univ.filter fun β ↦
      (∀ j, π_1 (β j) = α j) ∧ MvPolynomial.eval₂ (PadicInt.toZModPow m) β h = 0
    let TotalSet : Finset (Fin n → ZMod (p ^ (m + 1))) := Finset.univ.filter fun γ ↦
      (∀ j, π'_1 (γ j) = α j) ∧ MvPolynomial.eval₂ (PadicInt.toZModPow (m + 1)) γ h = 0
    let liftTuple (β : Fin n → ZMod (p ^ m)) (t : Fin n → ZMod p) : Fin n → ZMod (p ^ (m + 1)) :=
      fun j ↦ liftZModCoord (β j) (t j)
    let FiberSet (β : Fin n → ZMod (p ^ m)) : Finset (Fin n → ZMod p) := Finset.univ.filter fun t ↦
      MvPolynomial.eval₂ (PadicInt.toZModPow (m + 1)) (liftTuple β t) h = 0
    have hbiUnion : TotalSet = BaseSet.biUnion (fun β ↦ (FiberSet β).image (liftTuple β)) := by
      ext γ
      simp only [TotalSet, BaseSet, FiberSet, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hγ1, hγ2⟩ ↦ ⟨fun j ↦ π_m (γ j), ⟨fun j ↦ (hπ_comp (γ j)).trans (hγ1 j), ?_⟩, ?_⟩,
        fun ⟨β, ⟨hβ1, _⟩, t, ht0, hγ⟩ ↦ ⟨fun j ↦ ?_, hγ ▸ ht0⟩⟩
      · have heval := congr_arg π_m hγ2
        rwa [map_zero, MvPolynomial.hom_eval₂,
          PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)] at heval
      · choose t ht using fun j ↦ exists_liftZModCoord_of_castHom_eq (rfl : π_m (γ j) = π_m (γ j))
        have htlift : liftTuple (fun j ↦ π_m (γ j)) t = γ := funext ht
        exact ⟨t, htlift.symm ▸ hγ2, htlift⟩
      · rw [← hγ, ← hπ_comp, show π_m (liftZModCoord (β j) (t j)) = β j from
          castHom_liftZModCoord (β j) (t j), hβ1 j]
    have hdisj : (BaseSet : Set (Fin n → ZMod (p ^ m))).PairwiseDisjoint
        (fun β ↦ (FiberSet β).image (liftTuple β)) := fun β₁ _ β₂ _ hne ↦
      Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ hne <| by
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨t₂, _, h12⟩ := Finset.mem_image.mp h₂
        ext j; have hj := congr_arg π_m (congr_fun h12 j)
        rw [show π_m (liftZModCoord (β₂ j) (t₂ j)) = β₂ j from castHom_liftZModCoord _ _,
          show π_m (liftZModCoord (β₁ j) (t₁ j)) = β₁ j from castHom_liftZModCoord _ _] at hj
        exact hj.symm
    have hinj (β : Fin n → ZMod (p ^ m)) : Function.Injective (liftTuple β) := fun t₁ t₂ h12 ↦
      funext fun j ↦ liftZModCoord_injective (β j) (congr_fun h12 j)
    have hTotal_card :
        Nat.card {γ : Fin n → ZMod (p ^ (m + 1)) |
          (∀ j, π'_1 (γ j) = α j) ∧ MvPolynomial.eval₂ (PadicInt.toZModPow (m + 1)) γ h = 0} =
        #TotalSet := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype TotalSet (fun _ ↦ by simp [TotalSet])]
    have hBase_card : #BaseSet = p ^ ((n - 1) * (m - 1)) := by
      rw [← ih, Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype BaseSet
        (fun _ ↦ by dsimp [BaseSet]; rw [Finset.mem_filter]; simp [π_1])).symm
    rw [hTotal_card, hbiUnion, Finset.card_biUnion hdisj]
    have hsum_fibers :
        (∑ β ∈ BaseSet, #((FiberSet β).image (liftTuple β))) = #BaseSet * p ^ (n - 1) := by
      calc (∑ β ∈ BaseSet, #((FiberSet β).image (liftTuple β)))
          = ∑ _β ∈ BaseSet, p ^ (n - 1) := Finset.sum_congr rfl fun β hβ ↦ by
            obtain ⟨hβ1, hβ2⟩ := (Finset.mem_filter.mp hβ).2
            rw [Finset.card_image_of_injective _ (hinj β)]
            exact card_hensel_step_fiber hm h α hi₀ β hβ1 hβ2
        _ = #BaseSet * p ^ (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum_fibers, hBase_card, ← pow_add]; congr 1
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    calc (n - 1) * (m - 1) + (n - 1) = (n - 1) * ((m - 1) + 1) := by ring
      _ = (n - 1) * (m + 1 - 1) := by rw [hm1, Nat.add_sub_cancel]

/-- Multivariate Hensel lifting over `ℤ`: if `h ∈ ℤ[x₁, …, x_n]` and `α ∈ (ℤ/pℤ)^n` satisfy
`h(α) = 0` in `ℤ/pℤ` and `(∂h/∂x_i)(α) ≠ 0` in `ℤ/pℤ` for some `i`, then for every `k ≥ 1` there
are `p^{(n - 1)(k - 1)}` tuples `β ∈ (ℤ/p^kℤ)^n` reducing to `α` modulo `p` with `h(β) = 0` in
`ℤ/p^kℤ` (`v5_Submitted.tex:865-881`). -/
theorem natCard_hensel_lifts_int {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (h : MvPolynomial (Fin n) ℤ) (α : Fin n → ZMod p)
    (hzero : MvPolynomial.aeval α h = 0)
    (hderiv : ∃ i : Fin n, MvPolynomial.aeval α (MvPolynomial.pderiv i h) ≠ 0) :
    Nat.card {β : Fin n → ZMod (p ^ k) |
      (∀ j, ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (β j) = α j) ∧
        MvPolynomial.aeval β h = 0} =
      p ^ ((n - 1) * (k - 1)) := by
  let h_p : MvPolynomial (Fin n) ℤ_[p] := MvPolynomial.map (Int.castRingHom ℤ_[p]) h
  have hcomp₁ : PadicInt.toZMod.comp (Int.castRingHom ℤ_[p]) = algebraMap ℤ (ZMod p) :=
    RingHom.ext_int _ _
  have hcomp_k :
      (PadicInt.toZModPow k).comp (Int.castRingHom ℤ_[p]) = algebraMap ℤ (ZMod (p ^ k)) :=
    RingHom.ext_int _ _
  have heval₁ (q : MvPolynomial (Fin n) ℤ) :
      MvPolynomial.eval₂ PadicInt.toZMod α (MvPolynomial.map (Int.castRingHom ℤ_[p]) q) =
        MvPolynomial.aeval α q := by
    rw [MvPolynomial.eval₂_map, hcomp₁, ← MvPolynomial.aeval_def]
  have heval_k (β : Fin n → ZMod (p ^ k)) :
      MvPolynomial.eval₂ (PadicInt.toZModPow k) β h_p = MvPolynomial.aeval β h := by
    rw [MvPolynomial.eval₂_map, hcomp_k, ← MvPolynomial.aeval_def]
  obtain ⟨i, hi⟩ := hderiv
  simpa only [heval_k] using natCard_hensel_lifts_padicInt hk h_p α (by rwa [heval₁ h])
    ⟨i, by rwa [MvPolynomial.pderiv_map, heval₁]⟩

private lemma aeval_const_poly_aeval_X {R : Type*} [CommRing R] (g : Polynomial ℤ) (x : R) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ x)
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) g) =
      Polynomial.aeval x g := by
  change (MvPolynomial.aeval (fun _ : Fin 1 ↦ x)).comp
    (Polynomial.aeval (MvPolynomial.X 0)) g = Polynomial.aeval x g
  congr 1; ext; simp

private lemma pderiv_zero_poly_aeval_X (g : Polynomial ℤ) :
    MvPolynomial.pderiv (0 : Fin 1)
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) g) =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) g.derivative := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c =>
    cases m with
    | zero => simp
    | succ d =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, one_mul, Derivation.map_smul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, mul_one, Nat.add_sub_cancel, mul_smul]
      simp [Algebra.smul_def, mul_comm]

/-- Univariate Hensel lifting over `ℤ`: a simple root `a₀ ∈ ℤ/pℤ` of `g ∈ ℤ[X]`
(`g(a₀) = 0` and `g'(a₀) ≠ 0` in `ℤ/pℤ`) lifts for every `k ≥ 1` to a unique root
`b ∈ ℤ/p^kℤ` of `g` reducing to `a₀` modulo `p`
(`v5_Submitted.tex:865-881, 930, 986`). -/
theorem existsUnique_hensel_lift_univariate_int {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (g : Polynomial ℤ) (a₀ : ZMod p)
    (hzero : Polynomial.aeval a₀ g = 0) (hderiv : Polynomial.aeval a₀ g.derivative ≠ 0) :
    ∃! b : ZMod (p ^ k),
      ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) b = a₀ ∧
        Polynomial.aeval b g = 0 := by
  let h : MvPolynomial (Fin 1) ℤ := Polynomial.aeval (MvPolynomial.X 0) g
  have hzero' : MvPolynomial.aeval (fun _ : Fin 1 ↦ a₀) h = 0 := by rwa [aeval_const_poly_aeval_X]
  have hderiv' : ∃ i : Fin 1,
      MvPolynomial.aeval (fun _ : Fin 1 ↦ a₀) (MvPolynomial.pderiv i h) ≠ 0 :=
    ⟨0, by rw [show MvPolynomial.pderiv 0 h = _ from pderiv_zero_poly_aeval_X g,
      aeval_const_poly_aeval_X]; exact hderiv⟩
  have hcard := natCard_hensel_lifts_int hk h (fun _ ↦ a₀) hzero' hderiv'
  rw [Nat.sub_self, zero_mul, pow_zero] at hcard
  let S := {β : Fin 1 → ZMod (p ^ k) |
    (∀ j, ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (β j) = a₀) ∧
      MvPolynomial.aeval β h = 0}
  obtain ⟨⟨β₀, hβ₀₁, hβ₀₂⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp hcard
  refine ⟨β₀ 0, ⟨hβ₀₁ 0, ?_⟩, fun b ⟨hb₁, hb₂⟩ ↦ ?_⟩
  · have hβ₀_eq : β₀ = fun _ : Fin 1 ↦ β₀ 0 := funext fun j ↦ congr_arg β₀ (Subsingleton.elim j 0)
    rw [hβ₀_eq, aeval_const_poly_aeval_X] at hβ₀₂; exact hβ₀₂
  · have hmem : (fun _ : Fin 1 ↦ b) ∈ S := ⟨fun _ ↦ hb₁, by rwa [aeval_const_poly_aeval_X]⟩
    exact congr_arg (fun u : S ↦ u.1 0) (huniq ⟨fun _ ↦ b, hmem⟩)

end Papers.arxiv_2408_15648
