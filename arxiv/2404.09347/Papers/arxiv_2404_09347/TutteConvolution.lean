module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.UniformTutte
public import Mathlib.Algebra.Field.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Tutte Polynomial Convolutions, Whitney Rank Generating Function, and Broken Circuits

Formalizes the Tutte polynomial identities, the Whitney rank generating function and Kung's
four-parameter convolution-multiplication identity, the Kook–Reiner–Stanton convolution formula,
universal contraction-characteristic expansions, and Rota's broken-circuit coefficient theorem with
its thick-cocycle Pascal-triangle consequence in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09347.tuttePoly_eq_finsum_powerset`,
  `Papers.arxiv_2404_09347.not_forall_tuttePoly_eq_ground_sub_rk`: subset-sum expansion of
  `Matroid.tuttePoly` and counterexample to using `|E| - r(A)` as the nullity exponent.
- `Papers.arxiv_2404_09347.aeval_dual_tuttePoly`,
  `Papers.arxiv_2404_09347.charPoly_eq_neg_one_pow_tuttePoly`,
  `Papers.arxiv_2404_09347.charPoly_dual_eq_neg_one_pow_tuttePoly`,
  `Papers.arxiv_2404_09347.unif_tuttePoly_three_part`,
  `Papers.arxiv_2404_09347.aeval_tuttePoly_critical_hyperbola`: Whitney duality, characteristic
  polynomial specializations, three-part uniform Tutte sum, and critical-hyperbola evaluation.
- `Papers.arxiv_2404_09347.ncard_isLoop_add_ncard_isColoop`,
  `Papers.arxiv_2404_09347.tuttePoly_of_forall_isLoop_or_isColoop`,
  `Papers.arxiv_2404_09347.charPoly_of_forall_isLoop_or_isColoop`,
  `Papers.arxiv_2404_09347.not_forall_charPoly_all_coloops_eq_X_pow`,
  `Papers.arxiv_2404_09347.not_forall_tuttePoly_eq_add_of_not_isColoop`,
  `Papers.arxiv_2404_09347.charPoly_eq_sub_of_not_isColoop`: loop/coloop base cases, deletion-
  contraction recurrences, and sharpness counterexamples.
- `Papers.arxiv_2404_09347.whitneyRankPoly`,
  `Papers.arxiv_2404_09347.aeval_sub_one_whitneyRankPoly`,
  `Papers.arxiv_2404_09347.aeval_add_one_tuttePoly`,
  `Papers.arxiv_2404_09347.charPoly_eq_aeval_whitneyRankPoly`,
  `Papers.arxiv_2404_09347.charPoly_dual_eq_aeval_whitneyRankPoly`,
  `Papers.arxiv_2404_09347.aeval_whitneyRankPoly_inv`: Whitney rank generating function and
  variable-shift specializations.
- `Papers.arxiv_2404_09347.aeval_whitneyRankPoly_kung`,
  `Papers.arxiv_2404_09347.tuttePoly_eq_finsum_convolution`,
  `Papers.arxiv_2404_09347.aeval_tuttePoly_eq_finsum_convolution`,
  `Papers.arxiv_2404_09347.unif_tuttePoly_eq_add_slices`,
  `Papers.arxiv_2404_09347.pow_mul_whitneyRankPoly_eq_finsum_contract`,
  `Papers.arxiv_2404_09347.sub_one_pow_mul_tuttePoly_eq_finsum_contract`: Kung's four-parameter
  identity, Kook–Reiner–Stanton convolution, uniform slice splitting, and universal contraction-
  characteristic expansions.
- `Papers.arxiv_2404_09347.IsMaxBrokenCircuit`, `Papers.arxiv_2404_09347.IsMaxNBC`,
  `Papers.arxiv_2404_09347.IsMaxNBC.indep`,
  `Papers.arxiv_2404_09347.charPoly_coeff_eq_ncard_indep_isMaxNBC`,
  `Papers.arxiv_2404_09347.charPoly_coeff_eq_ncard_isMaxNBC`,
  `Papers.arxiv_2404_09347.charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge`,
  `Papers.arxiv_2404_09347.unif_charPoly_coeff_eq_choose`: maximum-element broken circuits,
  Rota's broken-circuit formula, and binomiality of major coefficients under thick cocircuits.

## Source correspondence

In `main.tex`:

- Section 3.1, lines 355–358: `tuttePoly_eq_finsum_corank_nullity`, `tuttePoly_eq_finsum_powerset`,
  `not_forall_tuttePoly_eq_ground_sub_rk`.
- Section 3.1, lines 359–363: `aeval_dual_tuttePoly`,
  `charPoly_eq_neg_one_pow_tuttePoly`, `charPoly_dual_eq_neg_one_pow_tuttePoly`.
- Section 3.1, line 366: `unif_tuttePoly_three_part`.
- Section 3.1, lines 368–373: `aeval_tuttePoly_critical_hyperbola`.
- Section 3.1, lines 375–379: `ncard_isLoop_add_ncard_isColoop`,
  `tuttePoly_of_forall_isLoop_or_isColoop`, `charPoly_of_forall_isLoop_or_isColoop`,
  `not_forall_charPoly_all_coloops_eq_X_pow`.
- Section 3.1, lines 381–389: `not_forall_tuttePoly_eq_add_of_not_isColoop`,
  `charPoly_eq_sub_of_not_isColoop`.
- Section 3.2, lines 395–419:
  `tuttePoly_eq_finsum_convolution`, `aeval_tuttePoly_eq_finsum_convolution`,
  `unif_tuttePoly_eq_add_slices`.
- Section 3.2, lines 421–447:
  `whitneyRankPoly`, `aeval_sub_one_whitneyRankPoly`, `aeval_add_one_tuttePoly`,
  `charPoly_eq_aeval_whitneyRankPoly`, `charPoly_dual_eq_aeval_whitneyRankPoly`,
  `aeval_whitneyRankPoly_inv`, `aeval_whitneyRankPoly_kung`,
  `pow_mul_whitneyRankPoly_eq_finsum_contract`, `sub_one_pow_mul_tuttePoly_eq_finsum_contract`.
- Section 3.4, lines 517–542: `IsMaxBrokenCircuit`, `IsMaxNBC`,
  `IsMaxNBC.indep`, `charPoly_coeff_eq_ncard_indep_isMaxNBC`, `charPoly_coeff_eq_ncard_isMaxNBC`,
  `charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge`, `unif_charPoly_coeff_eq_choose`.

## Formalization Notes

- Section 3.1, line 357 (`arXiv:2404.09347`): the displayed subset-sum definition of $T_M(x, y)$
  writes $(y - 1)^{|E| - r(A)}$ instead of $(y - 1)^{|A| - r(A)}$; verified false on $U_{1,1}$ in
  `not_forall_tuttePoly_eq_ground_sub_rk` and repaired in `tuttePoly_eq_finsum_powerset`.
- Section 3.1, line 378, equation `\label{chi_Mcolink}` (`arXiv:2404.09347`): when $E$ consists
  entirely of $j = n$ colinks, $\chi_M(z) = (z - 1)^n$ rather than $z^n$ for $n \ge 1$; verified on
  $U_{1,1}$ in `not_forall_charPoly_all_coloops_eq_X_pow` and repaired in
  `charPoly_of_forall_isLoop_or_isColoop`.
- Section 3.1, line 382 (`arXiv:2404.09347`): the sentence stating that any $e \in E$ different
  from a colink satisfies $T_M(x, y) = T_{M \setminus e}(x, y) + T_{M / e}(x, y)$ omits the
  requirement that $e$ also not be a link (loop), whereas the characteristic-polynomial recurrence
  `\label{chi_Mrec}` on line 388 holds for every non-colink including links; verified on $U_{0,1}$
  in `not_forall_tuttePoly_eq_add_of_not_isColoop` and `charPoly_eq_sub_of_not_isColoop`.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2404_09347

/-! ### 1. Finite Powerset Sum Helpers -/

section Helpers

variable {α : Type*}

private lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma rk_add_nullity_of_subset {M : Matroid α} [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.rk A + M.nullity A = A.ncard := by
  have hsub : A ∩ M.E = A := inter_eq_self_of_subset_left hA
  simpa [hsub] using M.rk_add_nullity (X := A) (hsub.symm ▸ M.set_finite A hA)

private lemma sum_powerset_mul_pow_card {R : Type*} [CommRing R] [DecidableEq α]
    (D : Finset α) (a b : R) :
    ∑ A ∈ D.powerset, a ^ A.card * b ^ (D \ A).card = (a + b) ^ D.card := by
  induction D using Finset.induction with
  | empty => simp
  | insert e D he ih =>
    rw [Finset.sum_powerset_insert he, Finset.card_insert_of_notMem he, pow_succ', add_mul,
      ← ih, add_comm (a * ∑ A ∈ D.powerset, _), Finset.mul_sum, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun A hA ↦ ?_)
      (Finset.sum_congr rfl fun A hA ↦ ?_)
    · have heA : e ∉ A := fun h ↦ he (Finset.mem_powerset.mp hA h)
      rw [Finset.insert_sdiff_of_notMem D heA,
        Finset.card_insert_of_notMem (fun h ↦ he (Finset.sdiff_subset h)), pow_succ']
      ring
    · have heA : e ∉ A := fun h ↦ he (Finset.mem_powerset.mp hA h)
      have hsdiff : insert e D \ insert e A = D \ A := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1.resolve_left (fun h ↦ hx2 (Or.inl h)),
          fun h ↦ hx2 (Or.inr h)⟩,
          fun ⟨hxD, hxA⟩ ↦ ⟨Or.inr hxD, fun h ↦ h.elim (fun hxe ↦ he (hxe ▸ hxD)) hxA⟩⟩
      rw [Finset.card_insert_of_notMem heA, hsdiff, pow_succ']
      ring

private lemma finsum_powerset_eq_sum_toFinset {R : Type*} [AddCommMonoid R]
    {s : Set α} (hs : s.Finite) (f : Set α → R) :
    (∑ᶠ A ∈ 𝒫 s, f A) = ∑ A ∈ hs.toFinset.powerset, f (A : Set α) := by
  have hbij : BijOn (fun A : Finset α ↦ (A : Set α))
      (hs.toFinset.powerset : Set (Finset α)) (𝒫 s) := by
    refine ⟨fun A hA ↦ ?_, Finset.coe_injective.injOn, fun B hB ↦ ?_⟩
    · have hsub : A ⊆ hs.toFinset := Finset.mem_powerset.mp hA
      exact (Finset.coe_subset.mpr hsub).trans hs.coe_toFinset.subset
    · refine ⟨(hs.subset hB).toFinset, ?_, (hs.subset hB).coe_toFinset⟩
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.coe_subset.mp (by simpa using hB)
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun _ _ ↦ rfl), finsum_mem_coe_finset]

private lemma charPoly_eq_finsum_powerset (M : Matroid α) :
    M.charPoly = ∑ᶠ A ∈ 𝒫 M.E, (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A :=
  M.charPoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A) (· ⊆ M.E)

private lemma aeval_eta_fin2 (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] p = p := by
  have h : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X := by ext i; fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_X_left_apply]

private lemma aeval_comp_fin2 {R : Type*} [CommSemiring R] [Algebra ℤ R] (f : Fin 2 → R)
    (g : Fin 2 → MvPolynomial (Fin 2) ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval f (MvPolynomial.aeval g p) =
      MvPolynomial.aeval ![MvPolynomial.aeval f (g 0), MvPolynomial.aeval f (g 1)] p := by
  have h : (MvPolynomial.aeval f).comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval ![MvPolynomial.aeval f (g 0), MvPolynomial.aeval f (g 1)] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact AlgHom.congr_fun h p

end Helpers

/-! ### 2. Tutte Polynomial Properties, Hyperbola, and Recurrences -/

section TutteProperties

variable {α : Type*} {M : Matroid α}

/-- Subset-sum expansion of `M.tuttePoly` over `𝒫 M.E` in terms of `corank` and `nullity`. -/
theorem tuttePoly_eq_finsum_corank_nullity (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
  M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
    (· ⊆ M.E)

/-- Subset-sum expansion of `M.tuttePoly` over `𝒫 M.E` with explicit rank-difference exponents
`M.rank - M.rk A` and `A.ncard - M.rk A`. -/
theorem tuttePoly_eq_finsum_powerset (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ (M.rank - M.rk A) *
        (MvPolynomial.X 1 - 1) ^ (A.ncard - M.rk A) := by
  rw [tuttePoly_eq_finsum_corank_nullity]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [M.corank_def, M.nullity_def, inter_eq_self_of_subset_left hA]

/-- Counterexample showing that replacing `A.ncard - M.rk A` by `M.E.ncard - M.rk A` in the subset
expansion of `M.tuttePoly` is false for `Matroid.unif 1 1`. -/
theorem not_forall_tuttePoly_eq_ground_sub_rk :
    ¬ ∀ (M : Matroid (Fin 1)), M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ (M.rank - M.rk A) *
        (MvPolynomial.X 1 - 1) ^ (M.E.ncard - M.rk A) := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![2, 3]) (h (Matroid.unif 1 1))
  rw [Matroid.unif_self_tuttePoly 1, pow_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
    finsum_powerset_eq_sum_toFinset (Matroid.unif 1 1).ground_finite, map_sum] at h1
  have hto : (Matroid.unif 1 1).ground_finite.toFinset = (Finset.univ : Finset (Fin 1)) := by
    ext x; simp
  have hpow : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [hto, hpow, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})] at h1
  have hcardE : (Matroid.unif 1 1).E.ncard = 1 := by simp
  have hrank : (Matroid.unif 1 1).rank = 1 := by simp
  have hrk0 : (Matroid.unif 1 1).rk ((∅ : Finset (Fin 1)) : Set (Fin 1)) = 0 := by simp
  have hrk1 : (Matroid.unif 1 1).rk (({0} : Finset (Fin 1)) : Set (Fin 1)) = 1 := by
    rw [Matroid.unif_rk_eq]; simp
  simp only [hrank, hcardE, hrk0, hrk1, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  norm_num at h1

/-- Whitney duality for evaluated Tutte polynomials: `T_{M^*}(x, y) = T_M(y, x)`. -/
theorem aeval_dual_tuttePoly [M.Finite] {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] M✶.tuttePoly = MvPolynomial.aeval ![y, x] M.tuttePoly := by
  rw [M.dual_tuttePoly, MvPolynomial.aeval_rename]
  have hswap : (![x, y] : Fin 2 → R) ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i; fin_cases i <;> simp
  rw [hswap]

/-- Characteristic polynomial of `M` expressed via `M.tuttePoly`:
`χ_M(z) = (-1)^{r(M)} T_M(1 - z, 0)`. -/
theorem charPoly_eq_neg_one_pow_tuttePoly [M.Finite] :
    M.charPoly =
      (-1 : Polynomial ℤ) ^ M.rank * MvPolynomial.aeval ![1 - Polynomial.X, 0] M.tuttePoly :=
  M.charPoly_eq_aeval_tuttePoly

/-- Characteristic polynomial of the dual matroid `M✶` expressed via `M.tuttePoly`:
`χ_{M^*}(z) = (-1)^{|E| - r(M)} T_M(0, 1 - z)`. -/
theorem charPoly_dual_eq_neg_one_pow_tuttePoly [M.Finite] :
    M✶.charPoly =
      (-1 : Polynomial ℤ) ^ (M.E.ncard - M.rank) *
        MvPolynomial.aeval ![0, 1 - Polynomial.X] M.tuttePoly := by
  have hr : M✶.rank = M.E.ncard - M.rank := by have := M.rank_add_dual_rank; omega
  rw [M✶.charPoly_eq_aeval_tuttePoly, hr]
  exact congr_arg ((-1 : Polynomial ℤ) ^ (M.E.ncard - M.rank) * ·)
    (aeval_dual_tuttePoly (M := M) (1 - Polynomial.X) 0)

/-- Three-part binomial subset expansion of `(Matroid.unif m n).tuttePoly` for `m ≤ n`. -/
theorem unif_tuttePoly_three_part {m n : ℕ} (hm : m ≤ n) :
    (Matroid.unif m n).tuttePoly =
      (∑ i ∈ Finset.range m,
        (n.choose i : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 - 1) ^ (m - i)) +
      (n.choose m : MvPolynomial (Fin 2) ℤ) +
      ∑ i ∈ Finset.Icc (m + 1) n,
        (n.choose i : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 1 - 1) ^ (i - m) := by
  rw [tuttePoly_eq_finsum_powerset,
    finsum_powerset_eq_sum_toFinset (Matroid.unif m n).ground_finite]
  have hto : (Matroid.unif m n).ground_finite.toFinset = (Finset.univ : Finset (Fin n)) := by
    ext x; simp
  rw [hto]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powerset) (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (A.card_le_univ.trans_eq (Fintype.card_fin n))))
    (fun A : Finset (Fin n) ↦
      (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
          ((Matroid.unif m n).rank - (Matroid.unif m n).rk (A : Set (Fin n))) *
        (MvPolynomial.X 1 - 1) ^
          ((A : Set (Fin n)).ncard - (Matroid.unif m n).rk (A : Set (Fin n))))).symm
  rw [hfib]
  have hstep : ∀ i ∈ Finset.range (n + 1),
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset with A.card = i,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            ((Matroid.unif m n).rank - (Matroid.unif m n).rk (A : Set (Fin n))) *
          (MvPolynomial.X 1 - 1) ^
            ((A : Set (Fin n)).ncard - (Matroid.unif m n).rk (A : Set (Fin n)))) =
      (n.choose i : MvPolynomial (Fin 2) ℤ) *
        ((MvPolynomial.X 0 - 1) ^ (m - min i m) * (MvPolynomial.X 1 - 1) ^ (i - min i m)) := by
    intro i _
    have hfilt : {A ∈ (Finset.univ : Finset (Fin n)).powerset | A.card = i} =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst : ∀ A ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            ((Matroid.unif m n).rank - (Matroid.unif m n).rk (A : Set (Fin n))) *
          (MvPolynomial.X 1 - 1) ^
            ((A : Set (Fin n)).ncard - (Matroid.unif m n).rk (A : Set (Fin n))) =
        (MvPolynomial.X 0 - 1) ^ (m - min i m) * (MvPolynomial.X 1 - 1) ^ (i - min i m) := by
      intro A hA
      have hcard : A.card = i := (Finset.mem_powersetCard.mp hA).2
      rw [Matroid.unif_rank_eq, min_eq_right hm, Matroid.unif_rk_eq, Set.ncard_coe_finset, hcard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hIco : Finset.Ico (m + 1) (n + 1) = Finset.Icc (m + 1) n := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hm),
    Finset.sum_range_succ, hIco]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [min_eq_left him.le, Nat.sub_self, pow_zero, mul_one]
    · simp
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmi : m ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [min_eq_right hmi, Nat.sub_self, pow_zero, one_mul]

/-- Evaluation of `M.tuttePoly` along the critical hyperbola `(x - 1) * (y - 1) = 1`:
`T_M(x, y) = x^{|E|} (x - 1)^{r(M) - |E|}`. -/
theorem aeval_tuttePoly_critical_hyperbola [M.Finite] {K : Type*} [Field K] {x y : K}
    (hxy : (x - 1) * (y - 1) = 1) :
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      x ^ M.E.ncard * (x - 1) ^ ((M.rank : ℤ) - (M.E.ncard : ℤ)) := by
  classical
  have hx1 : x - 1 ≠ 0 := fun h0 ↦ by
    have hxy' := hxy
    rw [h0, zero_mul] at hxy'
    exact zero_ne_one hxy'
  have hy1 : y - 1 = (x - 1)⁻¹ := eq_inv_of_mul_eq_one_right hxy
  rw [tuttePoly_eq_finsum_corank_nullity,
    finsum_powerset_eq_sum_toFinset M.ground_finite, map_sum]
  have hterm : ∀ A ∈ M.ground_finite.toFinset.powerset,
      MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ M.corank (A : Set α) *
            (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set α)) =
        (x - 1) ^ M.rank *
          ((x - 1)⁻¹ ^ A.card * (1 : K) ^ (M.ground_finite.toFinset \ A).card) := by
    intro A hA
    have hAE : (A : Set α) ⊆ M.E :=
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)).trans M.ground_finite.coe_toFinset.subset
    have hrk1 := M.rk_add_corank (A : Set α)
    have hrk2 := rk_add_nullity_of_subset hAE
    rw [Set.ncard_coe_finset] at hrk2
    simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hy1, one_pow, mul_one]
    have hone : ((x - 1) * (x - 1)⁻¹) ^ M.rk (A : Set α) = 1 := by
      rw [mul_inv_cancel₀ hx1, one_pow]
    calc (x - 1) ^ M.corank (A : Set α) * (x - 1)⁻¹ ^ M.nullity (A : Set α)
        = ((x - 1) * (x - 1)⁻¹) ^ M.rk (A : Set α) *
            ((x - 1) ^ M.corank (A : Set α) * (x - 1)⁻¹ ^ M.nullity (A : Set α)) := by
              rw [hone, one_mul]
      _ = ((x - 1) ^ M.rk (A : Set α) * (x - 1) ^ M.corank (A : Set α)) *
            ((x - 1)⁻¹ ^ M.rk (A : Set α) * (x - 1)⁻¹ ^ M.nullity (A : Set α)) := by
              rw [mul_pow]; ring
      _ = (x - 1) ^ M.rank * (x - 1)⁻¹ ^ A.card := by
              rw [← pow_add, ← pow_add, hrk1, hrk2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_mul_pow_card]
  have hcard : M.ground_finite.toFinset.card = M.E.ncard :=
    (ncard_eq_toFinset_card M.E M.ground_finite).symm
  have hsum_inv : (x - 1)⁻¹ + 1 = x * (x - 1)⁻¹ := by
    apply mul_right_cancel₀ hx1
    rw [add_mul, inv_mul_cancel₀ hx1, one_mul, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
    ring
  rw [hcard, hsum_inv, mul_pow, zpow_sub₀ hx1, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    inv_pow]
  ring

/-- If every ground element of a finite matroid `M` is either a loop or a coloop, the counts of
loops and coloops partition `M.E.ncard`. -/
theorem ncard_isLoop_add_ncard_isColoop [M.Finite]
    (h : ∀ e ∈ M.E, M.IsLoop e ∨ M.IsColoop e) :
    {e ∈ M.E | M.IsLoop e}.ncard + {e ∈ M.E | M.IsColoop e}.ncard = M.E.ncard := by
  have hdisj : Disjoint {e ∈ M.E | M.IsLoop e} {e ∈ M.E | M.IsColoop e} :=
    disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ ha.2.not_isColoop (hab ▸ hb.2)
  have hunion : {e ∈ M.E | M.IsLoop e} ∪ {e ∈ M.E | M.IsColoop e} = M.E := by
    ext e
    simp only [mem_union, mem_sep_iff]
    exact ⟨fun he ↦ he.elim And.left And.left,
      fun he ↦ (h e he).elim (fun hl ↦ Or.inl ⟨he, hl⟩) (fun hc ↦ Or.inr ⟨he, hc⟩)⟩
  rw [← ncard_union_eq hdisj (M.ground_finite.subset fun _ hx ↦ hx.1)
    (M.ground_finite.subset fun _ hx ↦ hx.1), hunion]

private lemma deleteElem_isLoop_or_isColoop_iff {e x : α}
    (he : M.IsLoop e ∨ M.IsColoop e) (hxe : x ≠ e) :
    ((M ＼ {e}).IsLoop x ↔ M.IsLoop x) ∧ ((M ＼ {e}).IsColoop x ↔ M.IsColoop x) := by
  refine ⟨by rw [delete_isLoop_iff, mem_singleton_iff, and_iff_left hxe], ?_⟩
  rw [← dual_isLoop_iff_isColoop, ← dual_isLoop_iff_isColoop, dual_delete]
  rcases he with hl | hc
  · have hcol : M✶.IsColoop e := dual_isLoop_iff_isColoop.mp (by simpa using hl)
    rw [contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hcol),
      delete_isLoop_iff, mem_singleton_iff, and_iff_left hxe]
  · have hdel : M ＼ {e} = M ／ {e} :=
      (contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hc)).symm
    have hdual : M✶ ／ {e} = M✶ ＼ {e} := by rw [← dual_delete, hdel, dual_contract]
    rw [hdual, delete_isLoop_iff, mem_singleton_iff, and_iff_left hxe]

/-- Base-case Tutte polynomial of a finite matroid whose ground set consists entirely of loops and
coloops: `T_M(x, y) = x^j y^i`. -/
theorem tuttePoly_of_forall_isLoop_or_isColoop [M.Finite]
    (h : ∀ e ∈ M.E, M.IsLoop e ∨ M.IsColoop e) :
    M.tuttePoly =
      MvPolynomial.X 0 ^ {e ∈ M.E | M.IsColoop e}.ncard *
        MvPolynomial.X 1 ^ {e ∈ M.E | M.IsLoop e}.ncard := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      (∀ e ∈ M.E, M.IsLoop e ∨ M.IsColoop e) →
      M.tuttePoly =
        MvPolynomial.X 0 ^ {e ∈ M.E | M.IsColoop e}.ncard *
          MvPolynomial.X 1 ^ {e ∈ M.E | M.IsLoop e}.ncard from
    this M.E.ncard M le_rfl h
  intro n
  induction n with
  | zero =>
    intro M _ h0 _
    have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (by omega)
    have hl : {e ∈ M.E | M.IsLoop e} = ∅ := subset_empty_iff.mp (by rw [← hE]; exact sep_subset _ _)
    have hc : {e ∈ M.E | M.IsColoop e} = ∅ :=
      subset_empty_iff.mp (by rw [← hE]; exact sep_subset _ _)
    rw [hl, hc, ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, ncard_empty, pow_zero, pow_zero,
      mul_one]
  | succ n ih =>
    intro M _ hle hM
    rcases eq_or_lt_of_le hle with hcard | hlt
    · obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
      have hdel_lt : (M ＼ {e}).E.ncard ≤ n := by
        have h1 := ncard_sdiff_singleton_add_one he M.ground_finite
        rw [delete_ground]; omega
      have hhe := hM e he
      have hdel_all : ∀ x ∈ (M ＼ {e}).E, (M ＼ {e}).IsLoop x ∨ (M ＼ {e}).IsColoop x := by
        intro x hx
        rw [delete_ground] at hx
        obtain ⟨hlx, hcx⟩ := deleteElem_isLoop_or_isColoop_iff hhe hx.2
        rw [hlx, hcx]
        exact hM x hx.1
      have hsetL : {x ∈ (M ＼ {e}).E | (M ＼ {e}).IsLoop x} =
          {x ∈ M.E | M.IsLoop x} \ {e} := by
        ext x
        change (x ∈ (M ＼ {e}).E ∧ (M ＼ {e}).IsLoop x) ↔
          (x ∈ M.E ∧ M.IsLoop x) ∧ x ≠ e
        rw [delete_ground, mem_sdiff, mem_singleton_iff]
        by_cases hxe : x = e
        · subst hxe; tauto
        · rw [(deleteElem_isLoop_or_isColoop_iff hhe hxe).1]; tauto
      have hsetC : {x ∈ (M ＼ {e}).E | (M ＼ {e}).IsColoop x} =
          {x ∈ M.E | M.IsColoop x} \ {e} := by
        ext x
        change (x ∈ (M ＼ {e}).E ∧ (M ＼ {e}).IsColoop x) ↔
          (x ∈ M.E ∧ M.IsColoop x) ∧ x ≠ e
        rw [delete_ground, mem_sdiff, mem_singleton_iff]
        by_cases hxe : x = e
        · subst hxe; tauto
        · rw [(deleteElem_isLoop_or_isColoop_iff hhe hxe).2]; tauto
      rcases hhe with hl | hc
      · have hnotC : e ∉ {x ∈ M.E | M.IsColoop x} := fun hx ↦ hl.not_isColoop hx.2
        have hinL : e ∈ {x ∈ M.E | M.IsLoop x} := ⟨he, hl⟩
        have hcardL := ncard_sdiff_singleton_add_one hinL
          (M.ground_finite.subset fun _ hx ↦ hx.1)
        rw [hl.tuttePoly_eq, ih (M ＼ {e}) hdel_lt hdel_all, hsetL, hsetC,
          sdiff_singleton_eq_self hnotC, ← hcardL, pow_succ]
        ring
      · have hnotL : e ∉ {x ∈ M.E | M.IsLoop x} := fun hx ↦ hx.2.not_isColoop hc
        have hinC : e ∈ {x ∈ M.E | M.IsColoop x} := ⟨he, hc⟩
        have hcardC := ncard_sdiff_singleton_add_one hinC
          (M.ground_finite.subset fun _ hx ↦ hx.1)
        rw [hc.tuttePoly_eq_deleteElem, ih (M ＼ {e}) hdel_lt hdel_all, hsetL, hsetC,
          sdiff_singleton_eq_self hnotL, ← hcardC, pow_succ]
        ring
    · exact ih M (Nat.lt_succ_iff.mp hlt) hM

/-- Base-case characteristic polynomial of a finite matroid whose ground set consists entirely of
loops and coloops: `(X - 1)^{|E|}` if all elements are coloops, and `0` otherwise. -/
theorem charPoly_of_forall_isLoop_or_isColoop [M.Finite]
    (h : ∀ e ∈ M.E, M.IsLoop e ∨ M.IsColoop e) :
    M.charPoly =
      if {e ∈ M.E | M.IsColoop e}.ncard = M.E.ncard then
        (Polynomial.X - 1) ^ M.E.ncard
      else 0 := by
  have hpart := ncard_isLoop_add_ncard_isColoop h
  split_ifs with hall
  · have hl0 : {e ∈ M.E | M.IsLoop e}.ncard = 0 := by omega
    have hCeq : {e ∈ M.E | M.IsColoop e} = M.E :=
      eq_of_subset_of_ncard_le (fun _ hx ↦ hx.1) (by omega) M.ground_finite
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBeq : B = M.E := Subset.antisymm hB.subset_ground fun e he ↦ by
      have hc : M.IsColoop e := (hCeq ▸ he).2
      exact hc.mem_of_isBase hB
    have hrank : M.rank = M.E.ncard := by rw [← hB.ncard_eq_rank, hBeq]
    rw [charPoly_eq_neg_one_pow_tuttePoly, tuttePoly_of_forall_isLoop_or_isColoop h, hall, hl0,
      hrank, pow_zero, mul_one, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, ← mul_pow]
    congr 1
    ring
  · have hl_ne : {e ∈ M.E | M.IsLoop e}.ncard ≠ 0 := by omega
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero hl_ne
    exact he.2.charPoly_eq_zero

/-- Counterexample showing that for a matroid of `n = 1` coloop (`Matroid.unif 1 1`), the
characteristic polynomial is `X - 1` rather than `X ^ 1`. -/
theorem not_forall_charPoly_all_coloops_eq_X_pow :
    (Matroid.unif 1 1).charPoly ≠ Polynomial.X ^ 1 := by
  have hall : ∀ e ∈ (Matroid.unif 1 1).E,
      (Matroid.unif 1 1).IsLoop e ∨ (Matroid.unif 1 1).IsColoop e := by
    intro e _; fin_cases e; exact Or.inr Matroid.unif_one_one_isColoop.1
  have hcol : {e ∈ (Matroid.unif 1 1).E | (Matroid.unif 1 1).IsColoop e} =
      (Matroid.unif 1 1).E := by
    ext e; fin_cases e; simp [Matroid.unif_one_one_isColoop.1]
  rw [charPoly_of_forall_isLoop_or_isColoop hall, hcol, ite_eq_left rfl]
  intro heq
  have h0 := congr_arg (Polynomial.eval 0) heq
  simp at h0

/-- Counterexample showing that the additive deletion-contraction identity
`T_M = T_{M \setminus {e}} + T_{M / {e}}` fails when `e` is a loop (`Matroid.unif 0 1`, `e = 0`),
even though `e` is not a coloop. -/
theorem not_forall_tuttePoly_eq_add_of_not_isColoop :
    ¬ ∀ (M : Matroid (Fin 1)) (e : Fin 1), e ∈ M.E → ¬ M.IsColoop e →
      M.tuttePoly = (M ＼ {e}).tuttePoly + (M ／ {e}).tuttePoly := by
  intro h
  have hl : (Matroid.unif 0 1).IsLoop 0 := Matroid.unif_zero_one_isLoop.1
  have heq := h (Matroid.unif 0 1) 0 (mem_univ 0) hl.not_isColoop
  have hdelE : ((Matroid.unif 0 1) ＼ {0}).E = ∅ := by
    ext x; fin_cases x; simp
  have hconE : ((Matroid.unif 0 1) ／ {0}).E = ∅ := by
    ext x; fin_cases x; simp
  rw [Matroid.unif_zero_tuttePoly 1, pow_one, ground_eq_empty_iff.mp hdelE,
    ground_eq_empty_iff.mp hconE, emptyOn_tuttePoly] at heq
  have h0 := congr_arg (MvPolynomial.eval ![0, 0]) heq
  simp at h0

/-- Deletion-contraction recurrence for `M.charPoly` valid for every non-coloop `e ∈ M.E`,
including when `e` is a loop. -/
theorem charPoly_eq_sub_of_not_isColoop [M.Finite] {e : α}
    (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    M.charPoly = (M ＼ {e}).charPoly - (M ／ {e}).charPoly := by
  by_cases hl : M.IsLoop e
  · rw [hl.charPoly_eq_zero, contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hl),
      sub_self]
  · exact M.charPoly_eq_sub_of_not_isLoop_of_not_isColoop he hl hc

end TutteProperties

/-! ### 3. Whitney Rank Generating Function, Kung's Identity, and Convolution -/

section WhitneyAndConvolution

variable {α : Type*} {M : Matroid α}

/-- The bivariate Whitney rank generating function
`R_M(u, v) = ∑_{A ⊆ E} u^{r(M) - r(A)} v^{|A| - r(A)}` of a matroid `M`. -/
noncomputable def whitneyRankPoly (M : Matroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ A ∈ 𝒫 M.E, MvPolynomial.X 0 ^ M.corank A * MvPolynomial.X 1 ^ M.nullity A

/-- Unfolded definition of `whitneyRankPoly`. -/
lemma whitneyRankPoly_def (M : Matroid α) :
    whitneyRankPoly M =
      ∑ᶠ A ∈ 𝒫 M.E, MvPolynomial.X 0 ^ M.corank A * MvPolynomial.X 1 ^ M.nullity A := rfl

/-- Evaluating `whitneyRankPoly M` at `(u, v)` in any commutative ring `R`. -/
@[simp, grind =]
theorem aeval_whitneyRankPoly [M.Finite] {R : Type*} [CommRing R] (u v : R) :
    MvPolynomial.aeval ![u, v] (whitneyRankPoly M) =
      ∑ᶠ A ∈ 𝒫 M.E, u ^ M.corank A * v ^ M.nullity A := by
  rw [whitneyRankPoly_def,
    map_finsum_mem_of_finite (MvPolynomial.aeval ![u, v]) M.ground_finite.powerset]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

/-- Shifting variables by `-1` in `whitneyRankPoly M` recovers `M.tuttePoly`:
`R_M(x - 1, y - 1) = T_M(x, y)`. -/
theorem aeval_sub_one_whitneyRankPoly [M.Finite] :
    MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] (whitneyRankPoly M) =
      M.tuttePoly := by
  exact (aeval_whitneyRankPoly (MvPolynomial.X 0 - 1) (MvPolynomial.X 1 - 1)).trans
    (tuttePoly_eq_finsum_corank_nullity M).symm

/-- Shifting variables by `+1` in `M.tuttePoly` recovers `whitneyRankPoly M`:
`T_M(u + 1, v + 1) = R_M(u, v)`. -/
theorem aeval_add_one_tuttePoly [M.Finite] :
    MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] M.tuttePoly =
      whitneyRankPoly M := by
  rw [← aeval_sub_one_whitneyRankPoly, aeval_comp_fin2]
  refine ( ?_ : _ = MvPolynomial.aeval
      (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ)
      (whitneyRankPoly M)).trans (aeval_eta_fin2 (whitneyRankPoly M))
  congr 1
  ext i; fin_cases i <;> simp

/-- Characteristic polynomial of `M` expressed via `whitneyRankPoly M`:
`χ_M(x) = (-1)^{r(M)} R_M(-x, -1)`. -/
theorem charPoly_eq_aeval_whitneyRankPoly [M.Finite] :
    M.charPoly =
      (-1 : Polynomial ℤ) ^ M.rank *
        MvPolynomial.aeval ![-Polynomial.X, -1] (whitneyRankPoly M) := by
  rw [charPoly_eq_neg_one_pow_tuttePoly, ← aeval_sub_one_whitneyRankPoly, aeval_comp_fin2]
  congr 2
  ext i; fin_cases i <;> simp

/-- Characteristic polynomial of `M✶` expressed via `whitneyRankPoly M`:
`χ_{M^*}(x) = (-1)^{|E| - r(M)} R_M(-1, -x)`. -/
theorem charPoly_dual_eq_aeval_whitneyRankPoly [M.Finite] :
    M✶.charPoly =
      (-1 : Polynomial ℤ) ^ (M.E.ncard - M.rank) *
        MvPolynomial.aeval ![-1, -Polynomial.X] (whitneyRankPoly M) := by
  rw [charPoly_dual_eq_neg_one_pow_tuttePoly, ← aeval_sub_one_whitneyRankPoly, aeval_comp_fin2]
  congr 2
  ext i; fin_cases i <;> simp

/-- Reciprocal hyperbola evaluation for `whitneyRankPoly M`:
`R_M(x, x⁻¹) = (x + 1)^{|E|} x^{r(M) - |E|}` for `x ≠ 0`. -/
theorem aeval_whitneyRankPoly_inv [M.Finite] {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    MvPolynomial.aeval ![x, x⁻¹] (whitneyRankPoly M) =
      (x + 1) ^ M.E.ncard * x ^ ((M.rank : ℤ) - (M.E.ncard : ℤ)) := by
  rw [← aeval_add_one_tuttePoly, aeval_comp_fin2]
  have hv :
      ![MvPolynomial.aeval ![x, x⁻¹]
          ((![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) 0),
        MvPolynomial.aeval ![x, x⁻¹]
          ((![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) 1)] =
      ![x + 1, x⁻¹ + 1] := by
    ext i; fin_cases i <;> simp
  rw [hv, aeval_tuttePoly_critical_hyperbola (by rw [add_sub_cancel_right, add_sub_cancel_right,
    mul_inv_cancel₀ hx]), add_sub_cancel_right]

private lemma restrict_corank_nullity_of_subset {A B : Set α}
    (hAE : A ⊆ M.E) (hBA : B ⊆ A) :
    (M ↾ A).corank B = M.rk A - M.rk B ∧ (M ↾ A).nullity B = M.nullity B := by
  have hBE : B ⊆ M.E := hBA.trans hAE
  have hrkA : (M ↾ A).rank = M.rk A := by
    rw [← rk_ground, restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
  refine ⟨by rw [corank_def, hrkA, M.restrict_rk_eq hBA], ?_⟩
  rw [nullity_def, nullity_def, restrict_ground_eq, inter_eq_self_of_subset_left hBA,
    inter_eq_self_of_subset_left hBE, M.restrict_rk_eq hBA]

private lemma contract_corank_nullity_of_subset [M.Finite] {A C : Set α}
    (hAE : A ⊆ M.E) (hCA : C ⊆ M.E \ A) :
    (M ／ A).corank C = M.corank (A ∪ C) ∧
      M.nullity A + (M ／ A).nullity C = M.nullity (A ∪ C) := by
  have hrank : (M ／ A).rank + M.rk A = M.rank := by
    have h := M.contract_rk_add_rk_eq A (M.E \ A)
    rw [sdiff_union_of_subset hAE, rk_ground, ← contract_ground, rk_ground] at h
    exact h
  have hrkC : (M ／ A).rk C + M.rk A = M.rk (A ∪ C) := by
    rw [union_comm]; exact M.contract_rk_add_rk_eq A C
  have hc1 := (M ／ A).rk_add_corank C
  have hc2 := M.rk_add_corank (A ∪ C)
  have hcorank : (M ／ A).corank C = M.corank (A ∪ C) := by omega
  refine ⟨hcorank, ?_⟩
  have hfinC : (M ／ A).Finite := ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
  have hnA := rk_add_nullity_of_subset hAE
  have hnC := rk_add_nullity_of_subset (M := M ／ A) (A := C) (by rw [contract_ground]; exact hCA)
  have hnAC := rk_add_nullity_of_subset (union_subset hAE (hCA.trans sdiff_subset))
  have hcard : (A ∪ C).ncard = A.ncard + C.ncard :=
    ncard_union_eq (disjoint_sdiff_right.mono_right hCA) (M.set_finite A hAE)
      (M.ground_finite.sdiff.subset hCA)
  omega

/-- Kung's four-parameter convolution-multiplication identity for `whitneyRankPoly M` over any
commutative ring `R`:
`R_M(λ ξ, x y) = ∑_{A ⊆ E} λ^{r(M) - r(A)} (-y)^{|A| - r(A)} R_{M|A}(-λ, -x) R_{M/A}(ξ, y)`. -/
theorem aeval_whitneyRankPoly_kung [M.Finite] {R : Type*} [CommRing R] (lam xi x y : R) :
    MvPolynomial.aeval ![lam * xi, x * y] (whitneyRankPoly M) =
      ∑ᶠ A ∈ 𝒫 M.E,
        lam ^ M.corank A * (-y) ^ M.nullity A *
          MvPolynomial.aeval ![-lam, -x] (whitneyRankPoly (M ↾ A)) *
          MvPolynomial.aeval ![xi, y] (whitneyRankPoly (M ／ A)) := by
  classical
  let E₀ : Finset α := M.ground_finite.toFinset
  have hE₀ : (E₀ : Set α) = M.E := M.ground_finite.coe_toFinset
  let base : Finset α → Finset α → R := fun B D ↦
    lam ^ M.corank (B : Set α) * xi ^ M.corank (D : Set α) *
      x ^ M.nullity (B : Set α) * y ^ M.nullity (D : Set α)
  rw [finsum_powerset_eq_sum_toFinset M.ground_finite]
  change _ = ∑ A ∈ E₀.powerset,
    lam ^ M.corank (A : Set α) * (-y) ^ M.nullity (A : Set α) *
      MvPolynomial.aeval ![-lam, -x] (whitneyRankPoly (M ↾ (A : Set α))) *
      MvPolynomial.aeval ![xi, y] (whitneyRankPoly (M ／ (A : Set α)))
  have houter : ∀ A ∈ E₀.powerset,
      lam ^ M.corank (A : Set α) * (-y) ^ M.nullity (A : Set α) *
          MvPolynomial.aeval ![-lam, -x] (whitneyRankPoly (M ↾ (A : Set α))) *
          MvPolynomial.aeval ![xi, y] (whitneyRankPoly (M ／ (A : Set α))) =
        ∑ B ∈ A.powerset, ∑ C ∈ (E₀ \ A).powerset,
          (-1 : R) ^ (A \ B).card * base B (A ∪ C) := by
    intro A hA
    have hAE : (A : Set α) ⊆ M.E := hE₀ ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
    have hfinR : (M ↾ (A : Set α)).Finite := ⟨A.finite_toSet⟩
    have hfinC : (M ／ (A : Set α)).Finite :=
      ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
    rw [aeval_whitneyRankPoly (-lam) (-x), aeval_whitneyRankPoly xi y,
      finsum_powerset_eq_sum_toFinset (M ↾ (A : Set α)).ground_finite,
      finsum_powerset_eq_sum_toFinset (M ／ (A : Set α)).ground_finite]
    have htoR : (M ↾ (A : Set α)).ground_finite.toFinset = A := by ext z; simp
    have htoC : (M ／ (A : Set α)).ground_finite.toFinset = E₀ \ A := by
      ext z; simp [E₀]
    rw [htoR, htoC, mul_assoc (lam ^ M.corank (A : Set α) * (-y) ^ M.nullity (A : Set α)),
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hBA : (B : Set α) ⊆ (A : Set α) := Finset.coe_subset.mpr (Finset.mem_powerset.mp hB)
    have hCA : (C : Set α) ⊆ M.E \ (A : Set α) := by
      rw [← hE₀, ← Finset.coe_sdiff]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hC)
    obtain ⟨hcR, hnR⟩ := restrict_corank_nullity_of_subset hAE hBA
    obtain ⟨hcC, hnC⟩ := contract_corank_nullity_of_subset hAE hCA
    rw [hcR, hnR, hcC, ← Finset.coe_union]
    have hrk_le : M.rk (B : Set α) ≤ M.rk (A : Set α) := M.rk_mono hBA
    have hrkA_le : M.rk (A : Set α) ≤ M.rank := M.rk_le_rank (A : Set α)
    have hcorank_sum : M.corank (A : Set α) + (M.rk (A : Set α) - M.rk (B : Set α)) =
        M.corank (B : Set α) := by
      rw [corank_def, corank_def]; omega
    have hsign_exp : (M.rk (A : Set α) - M.rk (B : Set α)) +
        M.nullity (B : Set α) + M.nullity (A : Set α) =
        (A \ B).card + 2 * M.nullity (B : Set α) := by
      have hn1 := rk_add_nullity_of_subset (hBA.trans hAE)
      have hn2 := rk_add_nullity_of_subset hAE
      rw [Set.ncard_coe_finset] at hn1 hn2
      have hcardAB : (A \ B).card + B.card = A.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hB)
      omega
    have hneg : ∀ (u : R) (k : ℕ), (-u) ^ k = (-1 : R) ^ k * u ^ k := fun u k ↦ by
      rw [show -u = (-1 : R) * u by ring, mul_pow]
    rw [hneg y, hneg lam, hneg x]
    have hprod :
        lam ^ M.corank (A : Set α) *
            ((-1 : R) ^ M.nullity (A : Set α) * y ^ M.nullity (A : Set α)) *
          (((-1 : R) ^ (M.rk (A : Set α) - M.rk (B : Set α)) *
              lam ^ (M.rk (A : Set α) - M.rk (B : Set α)) *
              ((-1 : R) ^ M.nullity (B : Set α) * x ^ M.nullity (B : Set α))) *
            (xi ^ M.corank (↑(A ∪ C) : Set α) * y ^ (M ／ (A : Set α)).nullity (C : Set α))) =
        ((-1 : R) ^ ((M.rk (A : Set α) - M.rk (B : Set α)) +
            M.nullity (B : Set α) + M.nullity (A : Set α))) *
          ((lam ^ (M.corank (A : Set α) + (M.rk (A : Set α) - M.rk (B : Set α)))) *
            xi ^ M.corank (↑(A ∪ C) : Set α) * x ^ M.nullity (B : Set α) *
            (y ^ (M.nullity (A : Set α) + (M ／ (A : Set α)).nullity (C : Set α)))) := by
      simp only [pow_add]
      ring
    have hnC' : M.nullity (A : Set α) + (M ／ (A : Set α)).nullity (C : Set α) =
        M.nullity (↑(A ∪ C) : Set α) := by
      rwa [Finset.coe_union]
    rw [hprod, hcorank_sum, hnC', hsign_exp, pow_add, pow_mul]
    simp [base]
  rw [Finset.sum_congr rfl houter]
  let S₁ : Finset (Σ _ : Finset α, Σ _ : Finset α, Finset α) :=
    E₀.powerset.sigma fun A ↦ A.powerset.sigma fun _ ↦ (E₀ \ A).powerset
  let S₂ : Finset (Σ _ : Finset α, Σ _ : Finset α, Finset α) :=
    E₀.powerset.sigma fun B ↦ (E₀.powerset.filter (B ⊆ ·)).sigma fun D ↦ (D \ B).powerset
  have hsig1 : (∑ A ∈ E₀.powerset, ∑ B ∈ A.powerset, ∑ C ∈ (E₀ \ A).powerset,
      (-1 : R) ^ (A \ B).card * base B (A ∪ C)) =
      ∑ p ∈ S₁, (-1 : R) ^ (p.1 \ p.2.1).card * base p.2.1 (p.1 ∪ p.2.2) := by
    simp only [S₁, Finset.sum_sigma']
  have hsig2 : (∑ p ∈ S₂, (-1 : R) ^ p.2.2.card * base p.1 p.2.1) =
      ∑ B ∈ E₀.powerset, ∑ D ∈ E₀.powerset.filter (B ⊆ ·), ∑ K ∈ (D \ B).powerset,
        (-1 : R) ^ K.card * base B D := by
    simp only [S₂, Finset.sum_sigma']
  have hbij : (∑ p ∈ S₁, (-1 : R) ^ (p.1 \ p.2.1).card * base p.2.1 (p.1 ∪ p.2.2)) =
      ∑ p ∈ S₂, (-1 : R) ^ p.2.2.card * base p.1 p.2.1 := by
    refine Finset.sum_nbij'
      (fun p ↦ ⟨p.2.1, p.1 ∪ p.2.2, p.1 \ p.2.1⟩)
      (fun q ↦ ⟨q.1 ∪ q.2.2, q.1, (q.2.1 \ q.1) \ q.2.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B, C⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      obtain ⟨hAE, hBA, hCE⟩ := hp
      refine ⟨hBA.trans hAE, ⟨Finset.union_subset hAE (hCE.trans Finset.sdiff_subset),
        hBA.trans Finset.subset_union_left⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢
      exact ⟨Or.inl hz.1, hz.2⟩
    · rintro ⟨B, D, K⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hq ⊢
      obtain ⟨hBE, ⟨hDE, hBD⟩, hKD⟩ := hq
      refine ⟨Finset.union_subset hBE (hKD.trans (Finset.sdiff_subset.trans hDE)),
        Finset.subset_union_left, ?_⟩
      intro z hz
      have hzD : z ∈ D := Finset.sdiff_subset (Finset.sdiff_subset hz)
      have hzB : z ∉ B := (Finset.mem_sdiff.mp (Finset.sdiff_subset hz)).2
      have hzK : z ∉ K := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨hDE hzD, fun h ↦ h.elim hzB hzK⟩
    · rintro ⟨A, B, C⟩ hp
      simp only [S₁, Finset.mem_sigma, Finset.mem_powerset] at hp
      obtain ⟨_, hBA, hCE⟩ := hp
      have h1 : B ∪ (A \ B) = A := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hz ↦ hBA hz) And.left,
          fun hz ↦ by by_cases hzB : z ∈ B <;> tauto⟩
      have h2 : ((A ∪ C) \ B) \ (A \ B) = C := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hzAC | hzC, hzB⟩, hzAB⟩
          · exact (hzAB ⟨hzAC, hzB⟩).elim
          · exact hzC
        · intro hzC
          have hzA : z ∉ A := (Finset.mem_sdiff.mp (hCE hzC)).2
          exact ⟨⟨Or.inr hzC, fun hzB ↦ hzA (hBA hzB)⟩, fun h ↦ hzA h.1⟩
      dsimp only
      rw [h1, h2]
    · rintro ⟨B, D, K⟩ hq
      simp only [S₂, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hq
      obtain ⟨_, ⟨_, hBD⟩, hKD⟩ := hq
      have h1 : B ∪ K ∪ ((D \ B) \ K) = D := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((hzB | hzK) | ⟨⟨hzD, _⟩, _⟩)
          · exact hBD hzB
          · exact (Finset.mem_sdiff.mp (hKD hzK)).1
          · exact hzD
        · intro hzD
          by_cases hzB : z ∈ B
          · exact Or.inl (Or.inl hzB)
          · by_cases hzK : z ∈ K
            · exact Or.inl (Or.inr hzK)
            · exact Or.inr ⟨⟨hzD, hzB⟩, hzK⟩
      have h2 : (B ∪ K) \ B = K := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzB | hzK, hznotB⟩
          · exact (hznotB hzB).elim
          · exact hzK
        · intro hzK
          exact ⟨Or.inr hzK, (Finset.mem_sdiff.mp (hKD hzK)).2⟩
      dsimp only
      rw [h1, h2]
    · rintro ⟨A, B, C⟩ _; rfl
  rw [hsig1, hbij, hsig2]
  have hcollapse : ∀ B ∈ E₀.powerset,
      (∑ D ∈ E₀.powerset.filter (B ⊆ ·), ∑ K ∈ (D \ B).powerset,
        (-1 : R) ^ K.card * base B D) =
      (lam * xi) ^ M.corank (B : Set α) * (x * y) ^ M.nullity (B : Set α) := by
    intro B hB
    have hinner : ∀ D ∈ E₀.powerset.filter (B ⊆ ·),
        (∑ K ∈ (D \ B).powerset, (-1 : R) ^ K.card * base B D) =
          if D = B then base B B else 0 := by
      intro D hD
      have hBD : B ⊆ D := (Finset.mem_filter.mp hD).2
      have hsumK : ∑ K ∈ (D \ B).powerset, (-1 : R) ^ K.card =
          ((-1 : R) + 1) ^ (D \ B).card := by
        simpa using sum_powerset_mul_pow_card (D \ B) (-1 : R) 1
      rw [← Finset.sum_mul, hsumK, neg_add_cancel, zero_pow_eq]
      by_cases hDB : D = B
      · subst hDB; simp
      · have hne : (D \ B).card ≠ 0 := by
          rw [ne_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact fun hsub ↦ hDB (Finset.Subset.antisymm hsub hBD)
        rw [ite_eq_right hne, ite_eq_right hDB, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_filter.mpr ⟨hB, Finset.Subset.refl B⟩)]
    simp only [base, mul_pow]
    ring
  rw [Finset.sum_congr rfl hcollapse, aeval_whitneyRankPoly (lam * xi) (x * y),
    finsum_powerset_eq_sum_toFinset M.ground_finite]

/-- Kook–Reiner–Stanton subset convolution formula for `M.tuttePoly`:
`T_M(x, y) = ∑_{A ⊆ E} T_{M|A}(0, y) T_{M/A}(x, 0)`. -/
theorem tuttePoly_eq_finsum_convolution [M.Finite] :
    M.tuttePoly =
      ∑ᶠ A ∈ 𝒫 M.E,
        MvPolynomial.aeval ![0, MvPolynomial.X 1] (M ↾ A).tuttePoly *
          MvPolynomial.aeval ![MvPolynomial.X 0, 0] (M ／ A).tuttePoly := by
  have hkung := aeval_whitneyRankPoly_kung (M := M)
    (1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0 - 1) (1 - MvPolynomial.X 1) (-1)
  have hlhs : MvPolynomial.aeval
      (![(1 : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 - 1), (1 - MvPolynomial.X 1) * (-1)] :
        Fin 2 → MvPolynomial (Fin 2) ℤ)
      (whitneyRankPoly M) = M.tuttePoly := by
    have hv : (![(1 : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 - 1),
        (1 - MvPolynomial.X 1) * (-1)] : Fin 2 → MvPolynomial (Fin 2) ℤ) =
        ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] := by
      ext i; fin_cases i <;> simp
    rw [hv, aeval_sub_one_whitneyRankPoly]
  refine hlhs.symm.trans (hkung.trans (finsum_mem_congr rfl fun A hA ↦ ?_))
  have hfinR : (M ↾ A).Finite := ⟨M.set_finite A hA⟩
  have hfinC : (M ／ A).Finite := ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
  rw [← aeval_sub_one_whitneyRankPoly (M := M ↾ A),
    ← aeval_sub_one_whitneyRankPoly (M := M ／ A), aeval_comp_fin2, aeval_comp_fin2,
    one_pow, neg_neg, one_pow, one_mul, one_mul]
  congr 1
  · congr 2; ext i; fin_cases i <;> simp
  · congr 2; ext i; fin_cases i <;> simp

/-- Ring-evaluated Kook–Reiner–Stanton convolution identity for `M.tuttePoly` over any commutative
ring `R`. -/
theorem aeval_tuttePoly_eq_finsum_convolution [M.Finite] {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      ∑ᶠ A ∈ 𝒫 M.E,
        MvPolynomial.aeval ![0, y] (M ↾ A).tuttePoly *
          MvPolynomial.aeval ![x, 0] (M ／ A).tuttePoly := by
  conv_lhs => rw [tuttePoly_eq_finsum_convolution]
  rw [map_finsum_mem_of_finite (MvPolynomial.aeval ![x, y]) M.ground_finite.powerset]
  refine finsum_mem_congr rfl fun A _ ↦ ?_
  rw [map_mul, aeval_comp_fin2, aeval_comp_fin2]
  simp

/-- Additive slice decomposition of `(Matroid.unif m n).tuttePoly` for `1 ≤ n` and `m ≤ n`:
`T_{U_{m,n}}(x, y) = T_{U_{m,n}}(x, 0) + T_{U_{m,n}}(0, y)`. -/
theorem unif_tuttePoly_eq_add_slices {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    (Matroid.unif m n).tuttePoly =
      MvPolynomial.aeval ![MvPolynomial.X 0, 0] (Matroid.unif m n).tuttePoly +
        MvPolynomial.aeval ![0, MvPolynomial.X 1] (Matroid.unif m n).tuttePoly := by
  have hn0 : n ≠ 0 := by omega
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · rw [Matroid.unif_zero_tuttePoly]
    simp [zero_pow hn0]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · rw [Matroid.unif_self_tuttePoly]
      simp [zero_pow hn0]
    · have hsplit := Matroid.unif_aeval_tuttePoly_split hm0 hmn
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
      exact (aeval_eta_fin2 (Matroid.unif m n).tuttePoly).symm.trans hsplit

/-- Universal contraction-characteristic expansion of `whitneyRankPoly M`:
`v^{r(M)} R_M(u, v) = ∑_{A ⊆ E} (1 + v)^{|A|} χ_{M/A}(u v)`. -/
theorem pow_mul_whitneyRankPoly_eq_finsum_contract [M.Finite] :
    MvPolynomial.X 1 ^ M.rank * whitneyRankPoly M =
      ∑ᶠ A ∈ 𝒫 M.E,
        (1 + MvPolynomial.X 1) ^ A.ncard *
          Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) (M ／ A).charPoly := by
  classical
  let E₀ : Finset α := M.ground_finite.toFinset
  have hE₀ : (E₀ : Set α) = M.E := M.ground_finite.coe_toFinset
  let u : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  rw [finsum_powerset_eq_sum_toFinset M.ground_finite]
  change v ^ M.rank * whitneyRankPoly M =
    ∑ A ∈ E₀.powerset,
      (1 + v) ^ (A : Set α).ncard * Polynomial.aeval (u * v) (M ／ (A : Set α)).charPoly
  have hexp : ∀ A ∈ E₀.powerset,
      (1 + v) ^ (A : Set α).ncard * Polynomial.aeval (u * v) (M ／ (A : Set α)).charPoly =
        ∑ C ∈ (E₀ \ A).powerset,
          (1 + v) ^ A.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ C.card *
            (u * v) ^ M.corank (↑(A ∪ C) : Set α) := by
    intro A hA
    have hAE : (A : Set α) ⊆ M.E := hE₀ ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
    have hfinC : (M ／ (A : Set α)).Finite :=
      ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
    have htoC : (M ／ (A : Set α)).ground_finite.toFinset = E₀ \ A := by ext z; simp [E₀]
    rw [Set.ncard_coe_finset, charPoly_eq_finsum_powerset,
      map_finsum_mem_of_finite (Polynomial.aeval (u * v)) (M ／ (A : Set α)).ground_finite.powerset,
      finsum_powerset_eq_sum_toFinset (M ／ (A : Set α)).ground_finite, htoC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hCA : (C : Set α) ⊆ M.E \ (A : Set α) := by
      rw [← hE₀, ← Finset.coe_sdiff]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hC)
    rw [map_mul, map_pow, map_pow, map_neg, map_one, Polynomial.aeval_X, Set.ncard_coe_finset,
      (contract_corank_nullity_of_subset hAE hCA).1, ← Finset.coe_union, mul_assoc]
  rw [Finset.sum_congr rfl hexp]
  let S₁ : Finset (Σ _ : Finset α, Finset α) := E₀.powerset.sigma fun A ↦ (E₀ \ A).powerset
  let S₂ : Finset (Σ _ : Finset α, Finset α) := E₀.powerset.sigma fun D ↦ D.powerset
  have hsig1 : (∑ A ∈ E₀.powerset, ∑ C ∈ (E₀ \ A).powerset,
      (1 + v) ^ A.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ C.card *
        (u * v) ^ M.corank (↑(A ∪ C) : Set α)) =
      ∑ p ∈ S₁, (1 + v) ^ p.1.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ p.2.card *
        (u * v) ^ M.corank (↑(p.1 ∪ p.2) : Set α) := by
    simp only [S₁, Finset.sum_sigma']
  have hsig2 : (∑ q ∈ S₂, (1 + v) ^ q.2.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ (q.1 \ q.2).card *
      (u * v) ^ M.corank (q.1 : Set α)) =
      ∑ D ∈ E₀.powerset, ∑ A ∈ D.powerset,
        (1 + v) ^ A.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ (D \ A).card *
          (u * v) ^ M.corank (D : Set α) := by
    simp only [S₂, Finset.sum_sigma']
  have hbij : (∑ p ∈ S₁, (1 + v) ^ p.1.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ p.2.card *
        (u * v) ^ M.corank (↑(p.1 ∪ p.2) : Set α)) =
      ∑ q ∈ S₂, (1 + v) ^ q.2.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ (q.1 \ q.2).card *
        (u * v) ^ M.corank (q.1 : Set α) := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 \ q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, C⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨D, A⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
      exact ⟨hq.2.trans hq.1, Finset.sdiff_subset_sdiff hq.1 Finset.Subset.rfl⟩
    · rintro ⟨A, C⟩ hp
      simp only [S₁, Finset.mem_sigma, Finset.mem_powerset] at hp
      have hsdiff : (A ∪ C) \ A = C := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hzA | hzC, hnotA⟩
          · exact (hnotA hzA).elim
          · exact hzC
        · intro hzC
          exact ⟨Or.inr hzC, (Finset.mem_sdiff.mp (hp.2 hzC)).2⟩
      dsimp only
      rw [hsdiff]
    · rintro ⟨D, A⟩ hq
      simp only [S₂, Finset.mem_sigma, Finset.mem_powerset] at hq
      have hunion : A ∪ (D \ A) = D := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hz ↦ hq.2 hz) And.left,
          fun hz ↦ by by_cases hzA : z ∈ A <;> tauto⟩
      dsimp only
      rw [hunion]
    · rintro ⟨A, C⟩ hp
      simp only [S₁, Finset.mem_sigma, Finset.mem_powerset] at hp
      have hsdiff : (A ∪ C) \ A = C := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
          fun hzC ↦ ⟨Or.inr hzC, (Finset.mem_sdiff.mp (hp.2 hzC)).2⟩⟩
      dsimp only
      rw [hsdiff]
  rw [hsig1, hbij, hsig2]
  have hinner : ∀ D ∈ E₀.powerset,
      (∑ A ∈ D.powerset,
        (1 + v) ^ A.card * (-1 : MvPolynomial (Fin 2) ℤ) ^ (D \ A).card *
          (u * v) ^ M.corank (D : Set α)) =
      v ^ M.rank * (u ^ M.corank (D : Set α) * v ^ M.nullity (D : Set α)) := by
    intro D hD
    have hDE : (D : Set α) ⊆ M.E := hE₀ ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hD)
    have hrk1 := M.rk_add_corank (D : Set α)
    have hrk2 := rk_add_nullity_of_subset hDE
    rw [Set.ncard_coe_finset] at hrk2
    have hexpD : M.corank (D : Set α) + D.card = M.rank + M.nullity (D : Set α) := by omega
    rw [← Finset.sum_mul, sum_powerset_mul_pow_card, show (1 + v) + (-1) = v by ring, mul_pow,
      mul_comm (v ^ D.card), mul_assoc, ← pow_add, hexpD, pow_add]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, whitneyRankPoly_def,
    finsum_powerset_eq_sum_toFinset M.ground_finite]

/-- Universal contraction-characteristic expansion of `M.tuttePoly`:
`(y - 1)^{r(M)} T_M(x, y) = ∑_{A ⊆ E} y^{|A|} χ_{M/A}((x - 1)(y - 1))`. -/
theorem sub_one_pow_mul_tuttePoly_eq_finsum_contract [M.Finite] :
    (MvPolynomial.X 1 - 1) ^ M.rank * M.tuttePoly =
      ∑ᶠ A ∈ 𝒫 M.E,
        MvPolynomial.X 1 ^ A.ncard *
          Polynomial.aeval ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1)) (M ／ A).charPoly := by
  let σ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.aeval (![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] :
      Fin 2 → MvPolynomial (Fin 2) ℤ)
  have h := congr_arg σ (pow_mul_whitneyRankPoly_eq_finsum_contract (M := M))
  rw [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    aeval_sub_one_whitneyRankPoly, map_finsum_mem_of_finite σ M.ground_finite.powerset] at h
  refine h.trans (finsum_mem_congr rfl fun A _ ↦ ?_)
  rw [map_mul, map_pow]
  have h1 : σ (1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.X 1 := by
    simp [σ]
  have hpoly : ∀ p : Polynomial ℤ,
      σ (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) p) =
      Polynomial.aeval ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 1 - 1))
        p := by
    have hext : σ.comp
        (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)) =
        Polynomial.aeval ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X 1 - 1)) := by
      apply Polynomial.algHom_ext
      simp [σ]
    exact AlgHom.congr_fun hext
  rw [h1, hpoly]

end WhitneyAndConvolution

/-! ### 4. Rota's Broken-Circuit Formula and Thick-Cocycle Binomiality -/

section BrokenCircuitsAndPascal

variable {α : Type*} {M : Matroid α}

/-- A subset `B` is a maximum-broken circuit of `M` with respect to `l : α → ℕ` if `B = C \ {e}`
for a circuit `C` of `M` and an element `e ∈ C` maximizing `l` on `C`. -/
def IsMaxBrokenCircuit (M : Matroid α) (l : α → ℕ) (B : Set α) : Prop :=
  ∃ C e, M.IsCircuit C ∧ e ∈ C ∧ (∀ x ∈ C, l x ≤ l e) ∧ B = C \ {e}

/-- Unfolded definition of `IsMaxBrokenCircuit`. -/
lemma isMaxBrokenCircuit_def (M : Matroid α) (l : α → ℕ) (B : Set α) :
    IsMaxBrokenCircuit M l B ↔
      ∃ C e, M.IsCircuit C ∧ e ∈ C ∧ (∀ x ∈ C, l x ≤ l e) ∧ B = C \ {e} := Iff.rfl

/-- A subset `I ⊆ M.E` contains no maximum-broken circuit of `M` with respect to `l : α → ℕ`. -/
def IsMaxNBC (M : Matroid α) (l : α → ℕ) (I : Set α) : Prop :=
  I ⊆ M.E ∧ ∀ ⦃B⦄, IsMaxBrokenCircuit M l B → ¬ B ⊆ I

/-- Unfolded definition of `IsMaxNBC`. -/
lemma isMaxNBC_def (M : Matroid α) (l : α → ℕ) (I : Set α) :
    IsMaxNBC M l I ↔ I ⊆ M.E ∧ ∀ ⦃B⦄, IsMaxBrokenCircuit M l B → ¬ B ⊆ I := Iff.rfl

private def isoRestrictSubtype (M : Matroid α) : M.Iso (M.restrictSubtype M.E) :=
  let g : M.E ≃ (M.restrictSubtype M.E).E :=
    { toFun := fun x ↦ ⟨x, by rw [restrictSubtype_ground]; exact mem_univ x⟩
      invFun := fun y ↦ y.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  Matroid.Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set M.E) = I := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩
        exact hyI
      · intro hxI
        exact ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩
    rw [himg, restrictSubtype_indep_iff]

@[instance_reducible]
private def dualLabelLinearOrder {l : α → ℕ} (hinj : Set.InjOn l M.E) : LinearOrder M.E :=
  LinearOrder.lift' (fun x : M.E ↦ OrderDual.toDual (l x.1)) fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (OrderDual.ofDual_inj.mp hxy))

private lemma dualLabelLinearOrder_le_iff {l : α → ℕ} (hinj : Set.InjOn l M.E) (x y : M.E) :
    @LE.le M.E (dualLabelLinearOrder hinj).toLE x y ↔ l y.1 ≤ l x.1 :=
  OrderDual.toDual_le_toDual

private lemma isMaxNBC_iff_restrictSubtype_isNBC {l : α → ℕ} (hinj : Set.InjOn l M.E)
    {I : Set α} (hIE : I ⊆ M.E) :
    IsMaxNBC M l I ↔
      @Matroid.IsNBC M.E (dualLabelLinearOrder hinj) (M.restrictSubtype M.E)
        ((isoRestrictSubtype M).image I) := by
  let _ : LinearOrder M.E := dualLabelLinearOrder hinj
  let φ := isoRestrictSubtype M
  let N := M.restrictSubtype M.E
  have hgroundN : ∀ S : Set M.E, S ⊆ N.E := fun _ ↦ by
    rw [restrictSubtype_ground]; exact subset_univ _
  have hsing : ∀ x : M.E, φ.image {x.1} = {x} := fun x ↦ by
    ext y
    rw [Matroid.Iso.image_def]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact Subtype.ext (mem_singleton_iff.mp hw)
    · intro hy
      rw [mem_singleton_iff] at hy
      subst y
      exact ⟨φ.toEquiv x, ⟨x, mem_singleton x.1, rfl⟩, rfl⟩
  rw [isMaxNBC_def, Matroid.isNBC_def, and_iff_right hIE, and_iff_right (φ.image_subset_ground I)]
  constructor
  · rintro h _ ⟨C', e', hC', he', rfl⟩ hsub
    have hCE : φ.symm.image C' ⊆ M.E := φ.symm.image_subset_ground C'
    have hC : M.IsCircuit (φ.symm.image C') := by
      rwa [← φ.isCircuit_image_iff hCE, φ.image_symm_image (hgroundN C')]
    have heC : e'.1 ∈ φ.symm.image C' := by
      have h1 : {e'} ⊆ C' := singleton_subset_iff.mpr he'.1
      have h2 := φ.symm.image_mono h1
      rwa [← hsing e', φ.symm_image_image (singleton_subset_iff.mpr e'.2),
        singleton_subset_iff] at h2
    have hmax : ∀ x ∈ φ.symm.image C', l x ≤ l e'.1 := by
      intro x hx
      have hxE : x ∈ M.E := hCE hx
      have hxC' : (⟨x, hxE⟩ : M.E) ∈ C' := by
        rw [← singleton_subset_iff, ← hsing ⟨x, hxE⟩, ← φ.image_symm_image (hgroundN C')]
        exact φ.image_mono (singleton_subset_iff.mpr hx)
      exact (dualLabelLinearOrder_le_iff hinj e' ⟨x, hxE⟩).mp (he'.2 hxC')
    refine h ⟨φ.symm.image C', e'.1, hC, heC, hmax, rfl⟩ ?_
    have hsub' := φ.symm.image_mono hsub
    rwa [φ.symm.image_sdiff, ← hsing e', φ.symm_image_image (singleton_subset_iff.mpr e'.2),
      φ.symm_image_image hIE] at hsub'
  · rintro h _ ⟨C, e, hC, heC, hmax, rfl⟩ hsub
    have hCE : C ⊆ M.E := hC.subset_ground
    have heE : e ∈ M.E := hCE heC
    let e' : M.E := ⟨e, heE⟩
    have hC' : N.IsCircuit (φ.image C) := (φ.isCircuit_image_iff hCE).mpr hC
    have he'C' : e' ∈ φ.image C := by
      rw [← singleton_subset_iff, ← hsing e']
      exact φ.image_mono (singleton_subset_iff.mpr heC)
    have hleast : IsLeast (φ.image C) e' := ⟨he'C', fun y hy ↦ by
      have hyC : y.1 ∈ C := by
        have h1 := φ.symm.image_mono (singleton_subset_iff.mpr hy)
        rwa [← hsing y, φ.symm_image_image (singleton_subset_iff.mpr y.2),
          φ.symm_image_image hCE, singleton_subset_iff] at h1
      exact (dualLabelLinearOrder_le_iff hinj e' y).mpr (hmax y.1 hyC)⟩
    refine h ⟨φ.image C, e', hC', hleast, rfl⟩ ?_
    rw [← hsing e', ← φ.image_sdiff]
    exact φ.image_mono hsub

/-- Every subset with no maximum-broken circuits under an injective labeling on `M.E` is
independent in `M`. -/
theorem IsMaxNBC.indep [M.Finite] {l : α → ℕ} {I : Set α}
    (hinj : Set.InjOn l M.E) (hI : IsMaxNBC M l I) : M.Indep I := by
  let _ : LinearOrder M.E := dualLabelLinearOrder hinj
  have hfinE : Finite M.E := M.ground_finite.to_subtype
  have hNfin : (M.restrictSubtype M.E).Finite :=
    ⟨by rw [restrictSubtype_ground]; exact finite_univ⟩
  have hNBC := (isMaxNBC_iff_restrictSubtype_isNBC hinj hI.1).mp hI
  exact ((isoRestrictSubtype M).indep_image_iff hI.1).mp hNBC.indep

/-- Rota's broken-circuit formula: for `k ≤ M.rank` and any labeling `l : α → ℕ` injective on
`M.E`, `(-1)^k` times the `(M.rank - k)`-th coefficient of `M.charPoly` counts the `k`-element
subsets of `M.E` containing no maximum-broken circuit. -/
theorem charPoly_coeff_eq_ncard_isMaxNBC [M.Finite] {l : α → ℕ} (hinj : Set.InjOn l M.E)
    {k : ℕ} (hk : k ≤ M.rank) :
    (-1 : ℤ) ^ k * M.charPoly.coeff (M.rank - k) =
      ({I : Set α | IsMaxNBC M l I ∧ I.ncard = k}.ncard : ℤ) := by
  classical
  let _ : LinearOrder M.E := dualLabelLinearOrder hinj
  have hfinE : Finite M.E := M.ground_finite.to_subtype
  let N := M.restrictSubtype M.E
  have hNfin : N.Finite := ⟨by rw [restrictSubtype_ground]; exact finite_univ⟩
  let φ := isoRestrictSubtype M
  have hbijNBC : BijOn φ.image {I : Set α | IsMaxNBC M l I} {J : Set M.E | N.IsNBC J} := by
    refine ⟨fun I hI ↦ (isMaxNBC_iff_restrictSubtype_isNBC hinj hI.1).mp hI,
      fun I₁ hI₁ I₂ hI₂ heq ↦ by
        rw [← φ.symm_image_image hI₁.1, heq, φ.symm_image_image hI₂.1],
      fun J hJ ↦ ?_⟩
    have hJE : J ⊆ N.E := hJ.subset_ground
    refine ⟨φ.symm.image J, ?_, φ.image_symm_image hJE⟩
    change IsMaxNBC M l (φ.symm.image J)
    rw [isMaxNBC_iff_restrictSubtype_isNBC hinj (φ.symm.image_subset_ground J),
      φ.image_symm_image hJE]
    exact hJ
  have hNsum : (∑ᶠ J : {J : Set M.E // N.IsNBC J},
      (-1 : Polynomial ℤ) ^ (J : Set M.E).ncard * Polynomial.X ^ (N.rank - (J : Set M.E).ncard)) =
      ∑ᶠ J ∈ {J : Set M.E | N.IsNBC J},
        (-1 : Polynomial ℤ) ^ J.ncard * Polynomial.X ^ (N.rank - J.ncard) :=
    finsum_subtype_eq_finsum_cond
      (f := fun J : Set M.E ↦ (-1 : Polynomial ℤ) ^ J.ncard * Polynomial.X ^ (N.rank - J.ncard))
      N.IsNBC
  have hchar : M.charPoly = ∑ᶠ I ∈ {I : Set α | IsMaxNBC M l I},
      (-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (M.rank - I.ncard) := by
    rw [φ.charPoly_eq, N.charPoly_eq_finsum_isNBC, hNsum]
    exact (finsum_mem_eq_of_bijOn φ.image hbijNBC fun I hI ↦ by
      have hI' : IsMaxNBC M l I := hI
      rw [φ.ncard_image hI'.1, φ.rank_eq]).symm
  have hfinNBC : {I : Set α | IsMaxNBC M l I}.Finite :=
    M.ground_finite.powerset.subset fun _ hI ↦ hI.1
  let coeffHom : Polynomial ℤ →+ ℤ :=
    { toFun := fun p ↦ p.coeff (M.rank - k)
      map_zero' := Polynomial.coeff_zero _
      map_add' := fun p q ↦ Polynomial.coeff_add p q _ }
  have hcoeff := congr_arg coeffHom hchar
  rw [map_finsum_mem_of_finite coeffHom hfinNBC] at hcoeff
  change M.charPoly.coeff (M.rank - k) = _ at hcoeff
  have hterm : ∀ I ∈ {I : Set α | IsMaxNBC M l I},
      coeffHom ((-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (M.rank - I.ncard)) =
        if I.ncard = k then (-1 : ℤ) ^ k else 0 := by
    intro I hI
    have hI' : IsMaxNBC M l I := hI
    have hIle : I.ncard ≤ M.rank := (hI'.indep hinj).rk_eq_ncard ▸ M.rk_le_rank I
    change ((-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (M.rank - I.ncard)).coeff
        (M.rank - k) = _
    have hc1 : (-1 : Polynomial ℤ) ^ I.ncard = Polynomial.C ((-1 : ℤ) ^ I.ncard) := by
      rw [map_pow, map_neg, map_one]
    rw [hc1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hiff : (M.rank - k = M.rank - I.ncard) ↔ I.ncard = k := by omega
    by_cases hik : I.ncard = k
    · rw [ite_eq_left (hiff.mpr hik), ite_eq_left hik, hik, mul_one]
    · rw [ite_eq_right (mt hiff.mp hik), ite_eq_right hik, mul_zero]
  rw [finsum_mem_congr rfl hterm] at hcoeff
  have hsplit : (∑ᶠ I ∈ {I : Set α | IsMaxNBC M l I},
      (if I.ncard = k then (-1 : ℤ) ^ k else 0)) =
      (-1 : ℤ) ^ k * ({I : Set α | IsMaxNBC M l I ∧ I.ncard = k}.ncard : ℤ) := by
    have hsub : {I : Set α | IsMaxNBC M l I ∧ I.ncard = k} ⊆ {I : Set α | IsMaxNBC M l I} :=
      fun _ h ↦ h.1
    rw [← finsum_mem_add_sdiff hsub hfinNBC]
    have h1 : (∑ᶠ I ∈ {I : Set α | IsMaxNBC M l I ∧ I.ncard = k},
        (if I.ncard = k then (-1 : ℤ) ^ k else 0)) =
        (-1 : ℤ) ^ k * ({I : Set α | IsMaxNBC M l I ∧ I.ncard = k}.ncard : ℤ) := by
      have hfin_k := hfinNBC.subset hsub
      rw [finsum_mem_congr rfl (fun _ (hI : IsMaxNBC M l _ ∧ _) ↦ ite_eq_left hI.2),
        finsum_mem_eq_finite_toFinset_sum _ hfin_k, Finset.sum_const, nsmul_eq_mul,
        ncard_eq_toFinset_card _ hfin_k, mul_comm]
    have h2 : (∑ᶠ I ∈ {I : Set α | IsMaxNBC M l I} \
        {I : Set α | IsMaxNBC M l I ∧ I.ncard = k},
        (if I.ncard = k then (-1 : ℤ) ^ k else 0)) = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun _ hI ↦
        ite_eq_right (fun hk' ↦ hI.2 ⟨hI.1, hk'⟩)
    rw [h1, h2, add_zero]
  rw [hcoeff, hsplit, ← mul_assoc, ← mul_pow]
  norm_num

/-- Rota's broken-circuit formula in explicit independent-set form: for `k ≤ M.rank` and any
labeling `l : α → ℕ` injective on `M.E`, `(-1)^k` times `M.charPoly.coeff (M.rank - k)` counts the
`k`-element independent subsets of `M.E` containing no maximum-broken circuit. -/
theorem charPoly_coeff_eq_ncard_indep_isMaxNBC [M.Finite] {l : α → ℕ} (hinj : Set.InjOn l M.E)
    {k : ℕ} (hk : k ≤ M.rank) :
    (-1 : ℤ) ^ k * M.charPoly.coeff (M.rank - k) =
      ({I : Set α | M.Indep I ∧ IsMaxNBC M l I ∧ I.ncard = k}.ncard : ℤ) := by
  rw [charPoly_coeff_eq_ncard_isMaxNBC hinj hk]
  congr 2
  ext I
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.indep hinj, h⟩, And.right⟩

/-- Thick-cocycle Pascal-triangle theorem: if every cocircuit of a finite matroid `M` has
cardinality at least `t`, then for all `k` with `k + 2 ≤ t` and `k ≤ M✶.rank`, `(-1)^k` times the
`(M✶.rank - k)`-th coefficient of `M✶.charPoly` equals `Nat.choose M.E.ncard k`. -/
theorem charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge [M.Finite] {t k : ℕ}
    (hcocirc : ∀ C, M.IsCocircuit C → t ≤ C.ncard) (hkt : k + 2 ≤ t) (hkr : k ≤ M✶.rank) :
    (-1 : ℤ) ^ k * M✶.charPoly.coeff (M✶.rank - k) = (M.E.ncard.choose k : ℤ) := by
  classical
  have hfinE : Fintype M.E := M.ground_finite.fintype
  let eFin : M.E ≃ Fin (Fintype.card M.E) := Fintype.equivFin M.E
  let l : α → ℕ := fun x ↦ if hx : x ∈ M.E then (eFin ⟨x, hx⟩ : ℕ) else 0
  have hinj : Set.InjOn l M✶.E := by
    intro x hx y hy hxy
    rw [dual_ground] at hx hy
    have hlx : l x = (eFin ⟨x, hx⟩ : ℕ) := dite_eq_left hx
    have hly : l y = (eFin ⟨y, hy⟩ : ℕ) := dite_eq_left hy
    rw [hlx, hly] at hxy
    exact congr_arg Subtype.val (eFin.injective (Fin.ext hxy))
  rw [charPoly_coeff_eq_ncard_isMaxNBC hinj hkr]
  have hset : {I : Set α | IsMaxNBC M✶ l I ∧ I.ncard = k} =
      (fun s : Finset α ↦ (s : Set α)) ''
        ((Finset.powersetCard k M.ground_finite.toFinset : Finset (Finset α)) :
          Set (Finset α)) := by
    ext I
    simp only [Set.mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hI, hcard⟩
      have hIE : I ⊆ M.E := by simpa using hI.1
      have hIfin : I.Finite := M.set_finite I hIE
      refine ⟨hIfin.toFinset, ⟨?_, ?_⟩, hIfin.coe_toFinset⟩
      · exact Finset.coe_subset.mp (by simpa using hIE)
      · rw [← ncard_eq_toFinset_card I hIfin, hcard]
    · rintro ⟨s, ⟨hsE, hscard⟩, rfl⟩
      have hsM : (s : Set α) ⊆ M.E :=
        (Finset.coe_subset.mpr hsE).trans M.ground_finite.coe_toFinset.subset
      refine ⟨⟨by simpa using hsM, ?_⟩, by rw [Set.ncard_coe_finset, hscard]⟩
      rintro B ⟨C, e, hC, heC, -, rfl⟩ hBs
      have hCM : M.IsCocircuit C := hC
      have hCfin : C.Finite := M.set_finite C hCM.subset_ground
      have htC : t ≤ C.ncard := hcocirc C hCM
      have hsdiff := ncard_sdiff_singleton_add_one heC hCfin
      have hle_s : (C \ {e}).ncard ≤ k := by
        rw [← hscard, ← Set.ncard_coe_finset]
        exact ncard_le_ncard hBs s.finite_toSet
      omega
  rw [hset, ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, ← ncard_eq_toFinset_card M.E M.ground_finite]

/-- Binomiality of all major coefficients of `(Matroid.unif m n).charPoly` except the constant
term: for `m ≤ n` and `k < m`, `(-1)^k` times the `(m - k)`-th coefficient equals `n.choose k`. -/
theorem unif_charPoly_coeff_eq_choose {m n k : ℕ} (hm : m ≤ n) (hk : k < m) :
    (-1 : ℤ) ^ k * (Matroid.unif m n).charPoly.coeff (m - k) = (n.choose k : ℤ) := by
  have hdual : (Matroid.unif (n - m) n)✶ = Matroid.unif m n := by
    rw [Matroid.unif_dual_eq (Nat.sub_le n m), Nat.sub_sub_self hm]
  have hrank : (Matroid.unif m n).rank = m := by
    rw [Matroid.unif_rank_eq, min_eq_right hm]
  have hcocirc : ∀ C, (Matroid.unif (n - m) n).IsCocircuit C → m + 1 ≤ C.ncard := by
    intro C hC
    change (Matroid.unif (n - m) n)✶.IsCircuit C at hC
    rw [hdual, Matroid.unif_isCircuit_iff] at hC
    have hC' : ((C.ncard : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by
      rw [C.toFinite.cast_ncard_eq, hC, Nat.cast_add, Nat.cast_one]
    have hcard : C.ncard = m + 1 := Nat.cast_inj.mp hC'
    omega
  have hcardE : (Matroid.unif (n - m) n).E.ncard = n := by simp
  have hkr : k ≤ (Matroid.unif (n - m) n)✶.rank := by rw [hdual, hrank]; omega
  have h := charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge
    (M := Matroid.unif (n - m) n) hcocirc (by omega) hkr
  rwa [hdual, hrank, hcardE] at h

end BrokenCircuitsAndPascal

end Papers.arxiv_2404_09347
