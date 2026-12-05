module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2401_17148.CTMCIntertwining

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Colored Exclusion Processes (Section 3.2)

Formalization of Section 3.2 of Caputo, Münch, and Salez, *Entropy and curvature: beyond the
Peres-Tetali conjecture* (`arXiv:2401.17148`):

1. **Generator, product stationary measure, and irreducibility**: `cepGenerator`, `cepStationary`,
   `cep_isReversibleMeasure`, `cep_vecMul_eq_zero`, and `cep_isIrreducible`.
2. **Killed random-walk Laplacian and spectral decomposition**: `cepLaplacian`,
   `neg_cepLaplacian_dotProduct_mulVec`, `neg_cepLaplacian_posDef`, `cepKilledTail`, and
   `cepKilledTail_eq_spectral`.
3. **Hamming curvature and entropic contraction**: `cepPairGenerator`, Hamming sectional curvature
   `cep_hasNonnegSectionalCurvature`, closed-set intertwining with `cepLaplacian`, and Corollary 3
   (`cep_relEntropy_le`).

## Main declarations

* `Papers.arxiv_2401_17148.cepGenerator`, `Papers.arxiv_2401_17148.cepStationary`,
  `Papers.arxiv_2401_17148.cepLaplacian`, `Papers.arxiv_2401_17148.cepKilledTail`,
  `Papers.arxiv_2401_17148.cepMaxKilledTail`.
* `Papers.arxiv_2401_17148.cep_isReversibleMeasure`,
  `Papers.arxiv_2401_17148.cep_isIrreducible`,
  `Papers.arxiv_2401_17148.neg_cepLaplacian_posDef`,
  `Papers.arxiv_2401_17148.cepKilledTail_eq_spectral`,
  `Papers.arxiv_2401_17148.cep_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.cep_relEntropy_le`.

## Source correspondence

* Section 3.2 (`Colored Exclusion Processes`, `sec:coloredex`):
  * Eq. `(def:CEP)`: `cepGenerator`, `cepGenerator_mulVec`, `cepStationary`,
    `cep_isReversibleMeasure`, `cep_isIrreducible`.
  * Matrix `Δ`: `cepLaplacian`, `neg_cepLaplacian_posDef`, `cepKilledTail`,
    `cepKilledTail_eq_spectral`.
  * Corollary 3 (`co:CEP`): `cep_hasNonnegSectionalCurvature`, `cep_relEntropy_le`.

## Formalization Notes

None for Section 3.2.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

section ColoredExclusion

variable {S : Type*}

/-- Off-diagonal transition rates of the Colored Exclusion Process on `Fin n → S`. -/
def cepOffDiag [DecidableEq S] (n : ℕ) (ν : S → ℝ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ)
    (x y : Fin n → S) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ y = x ∘ Equiv.swap i j then c i j else 0) +
    (∑ i : Fin n, if y = Function.update x i (y i) then r i * ν (y i) else 0)

/-- Markov generator $L$ of the Colored Exclusion Process on `Fin n → S`. -/
noncomputable def cepGenerator [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    Matrix (Fin n → S) (Fin n → S) ℝ :=
  jumpRateMatrix (cepOffDiag n ν c r)

/-- Off-diagonal entry evaluation of `cepGenerator`. -/
lemma cepGenerator_of_ne [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) {x y : Fin n → S} (hne : x ≠ y) :
    cepGenerator n ν c r x y = cepOffDiag n ν c r x y :=
  jumpRateMatrix_of_ne _ hne

/-- `cepGenerator` has zero row sums. -/
lemma sum_cepGenerator_row [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (x : Fin n → S) :
    ∑ y : Fin n → S, cepGenerator n ν c r x y = 0 :=
  sum_jumpRateMatrix_row _ x

/-- `cepGenerator` is a Markov generator when `c`, `r`, `ν` are nonnegative. -/
lemma isMarkovGenerator_cepGenerator [Fintype S] [DecidableEq S] {n : ℕ} {ν : S → ℝ}
    {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hν_nn : ∀ s, 0 ≤ ν s) (hc_nn : ∀ i j, 0 ≤ c i j) (hr_nn : ∀ i, 0 ≤ r i) :
    (cepGenerator n ν c r).IsMarkovGenerator := by
  rw [cepGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro x y _
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ ?_)
  · split_ifs
    · exact hc_nn i j
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (hr_nn i) (hν_nn (y i))
    · exact le_rfl

/-- Action of `cepGenerator` on observables `f : (Fin n → S) → ℝ`. -/
theorem cepGenerator_mulVec [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (f : (Fin n → S) → ℝ) (x : Fin n → S) :
    (cepGenerator n ν c r *ᵥ f) x =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then c i j * (f (x ∘ Equiv.swap i j) - f x) else 0) +
        ∑ i : Fin n, r i * ∑ σ : S, ν σ * (f (Function.update x i σ) - f x) := by
  have hlhs : (cepGenerator n ν c r *ᵥ f) x =
      ∑ y : Fin n → S, cepOffDiag n ν c r x y * (f y - f x) := by
    rw [Matrix.mulVec, dotProduct]
    have hrow : ∑ y : Fin n → S, cepGenerator n ν c r x y * f x = 0 := by
      rw [← Finset.sum_mul, sum_cepGenerator_row, zero_mul]
    have hswap : ∑ y : Fin n → S, (cepGenerator n ν c r x y * f y -
        cepGenerator n ν c r x y * f x) =
        ∑ y : Fin n → S, cepGenerator n ν c r x y * (f y - f x) :=
      Finset.sum_congr rfl fun y _ ↦ by ring
    rw [← sub_zero (∑ y, cepGenerator n ν c r x y * f y), ← hrow, ← Finset.sum_sub_distrib, hswap,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [cepGenerator_of_ne _ _ _ _ (Finset.ne_of_mem_erase hy).symm]
  rw [hlhs]
  simp only [cepOffDiag, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · simp [hij]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have h1 : ∀ y : Fin n → S,
        (if y = Function.update x i (y i) then r i * ν (y i) else 0) * (f y - f x) =
        ∑ σ : S, if y = Function.update x i σ then
          r i * (ν σ * (f (Function.update x i σ) - f x)) else 0 := fun y ↦ by
      by_cases hy : y = Function.update x i (y i)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), Finset.sum_eq_single (y i)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ← hy, mul_assoc]
        · intro σ _ hσ
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h, Function.update_self]) hσ
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), zero_mul]
        refine (Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hy).symm
        rw [h, Function.update_self]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Product stationary measure $\pi(x) = \prod_{i=1}^n \nu(x_i)$ for the Colored Exclusion
Process. -/
def cepStationary (n : ℕ) (ν : S → ℝ) (x : Fin n → S) : ℝ :=
  ∏ i : Fin n, ν (x i)

/-- Positivity of `cepStationary` when `ν > 0`. -/
lemma cepStationary_pos {n : ℕ} {ν : S → ℝ} (hν_pos : ∀ s, 0 < ν s) (x : Fin n → S) :
    0 < cepStationary n ν x :=
  Finset.prod_pos fun i _ ↦ hν_pos (x i)

/-- `cepStationary` is a probability distribution on `Fin n → S`. -/
lemma isProbDist_cepStationary [Fintype S] (n : ℕ) {ν : S → ℝ}
    (hν : IsProbDist ν) : IsProbDist (cepStationary n ν) := by
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ hν.nonneg (x i), ?_⟩
  simp only [cepStationary, ← Fintype.prod_sum, hν.sum_eq_one, Finset.prod_const_one]

/-- Reversibility of `cepGenerator` with respect to `cepStationary`. -/
theorem cep_isReversibleMeasure [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    IsReversibleMeasure (cepGenerator n ν c r) (cepStationary n ν) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [cepGenerator_of_ne _ _ _ _ hxy, cepGenerator_of_ne _ _ _ _ (Ne.symm hxy)]
    dsimp [cepOffDiag]
    rw [mul_add, mul_add]
    congr 1
    · have hswap_pi (i j : Fin n) : cepStationary n ν (x ∘ Equiv.swap i j) = cepStationary n ν x :=
        Fintype.prod_equiv (Equiv.swap i j) _ _ fun _ ↦ rfl
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · have heq : (y = x ∘ Equiv.swap i j) ↔ (x = y ∘ Equiv.swap i j) := by
          constructor <;> intro h <;> ext k <;> simp only [Function.comp_apply]
          · rw [h, Function.comp_apply, Equiv.swap_apply_self]
          · rw [h, Function.comp_apply, Equiv.swap_apply_self]
        by_cases hy : y = x ∘ Equiv.swap i j
        · have hx : x = y ∘ Equiv.swap i j := heq.mp hy
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hy⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hx⟩ h, hy, hswap_pi]
        · have hx : ¬ x = y ∘ Equiv.swap i j := fun h ↦ hy (heq.mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx, mul_zero, mul_zero]
      · simp [hij]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hy : y = Function.update x i (y i)
      · have hx : x = Function.update y i (x i) := by
          ext k
          by_cases hk : k = i
          · simp [hk]
          · rw [Function.update_of_ne hk, hy, Function.update_of_ne hk]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have hprod : cepStationary n ν x * ν (y i) = cepStationary n ν y * ν (x i) := by
          dsimp [cepStationary]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun k ↦ ν (y k)) (Finset.mem_univ i)]
          have heq_rest : ∏ k ∈ Finset.univ.erase i, ν (x k) =
              ∏ k ∈ Finset.univ.erase i, ν (y k) :=
            Finset.prod_congr rfl fun k hk ↦ by
              rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [heq_rest]; ring
        calc
          cepStationary n ν x * (r i * ν (y i))
              = r i * (cepStationary n ν x * ν (y i)) := by ring
          _ = r i * (cepStationary n ν y * ν (x i)) := by rw [hprod]
          _ = cepStationary n ν y * (r i * ν (x i)) := by ring
      · have hx : ¬ x = Function.update y i (x i) := fun h ↦ hy (by
          ext k
          by_cases hk : k = i
          · simp [hk]
          · rw [Function.update_of_ne hk, h, Function.update_of_ne hk])
        simp [hy, hx]

/-- Stationarity `π ᵥ* L = 0` for the Colored Exclusion Process. -/
lemma cep_vecMul_eq_zero [Fintype S] [DecidableEq S] {n : ℕ} {ν : S → ℝ}
    {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ} (hν_nn : ∀ s, 0 ≤ ν s)
    (hc_nn : ∀ i j, 0 ≤ c i j) (hr_nn : ∀ i, 0 ≤ r i) :
    cepStationary n ν ᵥ* cepGenerator n ν c r = 0 :=
  (cep_isReversibleMeasure n ν c r).vecMul_eq_zero
    (isMarkovGenerator_cepGenerator hν_nn hc_nn hr_nn)

/-- **Irreducibility** of the Colored Exclusion Process: if `Nontrivial S`, `NeZero n`, `ν > 0`,
and the support of `r` intersects every connected component of `{c > 0}`, then the off-diagonal
matrix `(cepGenerator n ν c r).offDiagPart` is irreducible. -/
theorem cep_isIrreducible [Fintype S] [DecidableEq S] [Nontrivial S] {n : ℕ} [NeZero n]
    {ν : S → ℝ} {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hν_pos : ∀ s, 0 < ν s) (hc_nn : ∀ i j, 0 ≤ c i j) (hc_sym : ∀ i j, c i j = c j i)
    (hr_nn : ∀ i, 0 ≤ r i)
    (hComp : ∀ i : Fin n, ∃ j : Fin n, 0 < r j ∧
      Relation.ReflTransGen (fun u v ↦ 0 < c u v) i j) :
    (cepGenerator n ν c r).offDiagPart.IsIrreducible := by
  let L := cepGenerator n ν c r
  have hL := isMarkovGenerator_cepGenerator (fun s ↦ (hν_pos s).le) hc_nn hr_nn
  have hnn : ∀ x y : Fin n → S, 0 ≤ L.offDiagPart x y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Matrix.offDiagPart_apply_of_ne _ hxy]
      exact hL.offDiag hxy
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hstep_swap : ∀ (x : Fin n → S) {a b : Fin n}, a ≠ b → 0 < c a b → x a ≠ x b →
      0 < L.offDiagPart x (x ∘ Equiv.swap a b) := by
    intro x a b hab hcab hxab
    have hne : x ≠ x ∘ Equiv.swap a b := fun h ↦ hxab (by
      have := congr_fun h a; simpa [Equiv.swap_apply_left] using this)
    rw [Matrix.offDiagPart_apply_of_ne _ hne]
    dsimp only [L]
    rw [cepGenerator_of_ne _ _ _ _ hne]
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> [exact mul_nonneg (hr_nn i) (hν_pos _).le; exact le_rfl])
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> [exact hc_nn i j; exact le_rfl])
        ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun j _ ↦ by
          split_ifs <;> [exact hc_nn a j; exact le_rfl])
          ⟨b, Finset.mem_univ b, by simp [hlt, hcab]⟩⟩
    · have hcba : 0 < c b a := by rwa [hc_sym b a]
      have hsw : x ∘ Equiv.swap a b = x ∘ Equiv.swap b a := by rw [Equiv.swap_comm]
      refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> [exact hc_nn i j; exact le_rfl])
        ⟨b, Finset.mem_univ b, Finset.sum_pos' (fun j _ ↦ by
          split_ifs <;> [exact hc_nn b j; exact le_rfl]) ⟨a, Finset.mem_univ a, by
          simp [hgt, hsw, hcba]⟩⟩
  have hstep_ref : ∀ (x : Fin n → S) (j : Fin n) (σ : S), 0 < r j → σ ≠ x j →
      0 < L.offDiagPart x (Function.update x j σ) := by
    intro x j σ hrj hσ
    have hne : x ≠ Function.update x j σ := fun h ↦ hσ (by
      have := congr_fun h j; simp only [Function.update_self] at this; exact this.symm)
    rw [Matrix.offDiagPart_apply_of_ne _ hne]
    dsimp only [L]
    rw [cepGenerator_of_ne _ _ _ _ hne]
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact hc_nn i k; exact le_rfl]) ?_
    refine Finset.sum_pos' (fun i _ ↦ by
      split_ifs <;> [exact mul_nonneg (hr_nn i) (hν_pos _).le; exact le_rfl])
      ⟨j, Finset.mem_univ j, ?_⟩
    have hupd : Function.update x j σ =
        Function.update x j (Function.update x j σ j) := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hupd h), Function.update_self]
    exact mul_pos hrj (hν_pos σ)
  have hpow_nn : ∀ (k : ℕ) (u v : Fin n → S), 0 ≤ (L.offDiagPart ^ k) u v := by
    intro k
    induction k with
    | zero =>
      intro u v
      by_cases huv : u = v <;> simp [huv]
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (hnn w v)
  have hpow_step : ∀ {k₁ k₂ : ℕ} {x y z : Fin n → S},
      0 < (L.offDiagPart ^ k₁) x y → 0 < (L.offDiagPart ^ k₂) y z →
      0 < (L.offDiagPart ^ (k₁ + k₂)) x z := by
    intro k₁ k₂ x y z h1 h2
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (hpow_nn k₁ x w) (hpow_nn k₂ w z))
      ⟨y, Finset.mem_univ y, mul_pos h1 h2⟩
  have hupdate_reach : ∀ (j i : Fin n),
      Relation.ReflTransGen (fun u v ↦ 0 < c u v) i j → 0 < r j →
      ∀ (x : Fin n → S) (σ : S), ∃ m : ℕ, 0 < (L.offDiagPart ^ m) x (Function.update x i σ) := by
    intro j i hij hrj
    induction hij using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro x σ
      by_cases hσ : σ = x j
      · refine ⟨0, ?_⟩
        rw [pow_zero, Function.update_eq_self_iff.mpr hσ, Matrix.one_apply_eq]
        exact zero_lt_one
      · exact ⟨1, by simpa using hstep_ref x j σ hrj hσ⟩
    | @head a b hab _ ih =>
      intro x σ
      by_cases hxa : x a = σ
      · refine ⟨0, ?_⟩
        rw [pow_zero, Function.update_eq_self_iff.mpr hxa.symm, Matrix.one_apply_eq]
        exact zero_lt_one
      · by_cases hne_ab : a = b
        · subst hne_ab; exact ih x σ
        · let x1 := x ∘ Equiv.swap a b
          have hx_x1 : ∃ m1 : ℕ, 0 < (L.offDiagPart ^ m1) x x1 := by
            by_cases hxab : x a = x b
            · have hx1_eq : x1 = x := by
                ext u; dsimp [x1]; rcases eq_or_ne u a with rfl | hua
                · simp [hxab]
                · rcases eq_or_ne u b with rfl | hub
                  · simp [hxab]
                  · simp [Equiv.swap_apply_of_ne_of_ne hua hub]
              exact ⟨0, by rw [pow_zero, hx1_eq, Matrix.one_apply_eq]; exact zero_lt_one⟩
            · exact ⟨1, by simpa using hstep_swap x hne_ab hab hxab⟩
          obtain ⟨m1, hm1⟩ := hx_x1
          obtain ⟨m2, hm2⟩ := ih x1 σ
          let x2 := Function.update x1 b σ
          let x3 := x2 ∘ Equiv.swap a b
          have hx3_eq : x3 = Function.update x a σ := by
            ext u
            dsimp [x3, x2, x1]
            rcases eq_or_ne u a with rfl | hua
            · simp [Equiv.swap_apply_left, Function.update_self]
            · rcases eq_or_ne u b with rfl | hub
              · simp [Equiv.swap_apply_right, Function.update_of_ne hne_ab,
                  Function.update_of_ne hua]
              · simp [Equiv.swap_apply_of_ne_of_ne hua hub, Function.update_of_ne hua,
                  Function.update_of_ne hub]
          have hx2_x3 : ∃ m3 : ℕ, 0 < (L.offDiagPart ^ m3) x2 x3 := by
            by_cases hx2ab : x2 a = x2 b
            · have heq23 : x3 = x2 := by
                ext u; dsimp [x3]; rcases eq_or_ne u a with rfl | hua
                · simp [hx2ab]
                · rcases eq_or_ne u b with rfl | hub
                  · simp [hx2ab]
                  · simp [Equiv.swap_apply_of_ne_of_ne hua hub]
              exact ⟨0, by rw [pow_zero, heq23, Matrix.one_apply_eq]; exact zero_lt_one⟩
            · exact ⟨1, by simpa using hstep_swap x2 hne_ab hab hx2ab⟩
          obtain ⟨m3, hm3⟩ := hx2_x3
          refine ⟨m1 + m2 + m3, ?_⟩
          rw [← hx3_eq]
          exact hpow_step (hpow_step hm1 hm2) hm3
  have hreach0 : ∀ x y : Fin n → S, ∃ m : ℕ, 0 < (L.offDiagPart ^ m) x y := by
    intro x y
    suffices h : ∀ (k : ℕ) (x' y' : Fin n → S), hammingDist x' y' ≤ k →
        ∃ m : ℕ, 0 < (L.offDiagPart ^ m) x' y' from
      h n x y (by simpa using hammingDist_le_card_fintype (x := x) (y := y))
    intro k
    induction k with
    | zero =>
      intro x' y' hk
      have heq : x' = y' := hammingDist_eq_zero.mp (Nat.le_zero.mp hk)
      subst heq
      exact ⟨0, by simp⟩
    | succ k ih =>
      intro x' y' hk
      by_cases heq : x' = y'
      · subst heq; exact ⟨0, by simp⟩
      · have hex : ∃ i : Fin n, x' i ≠ y' i := by
          by_contra hall
          push Not at hall
          exact heq (funext hall)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨j, hrj, hij⟩ := hComp i
        obtain ⟨m1, hm1⟩ := hupdate_reach j i hij hrj x' (y' i)
        have hhd : hammingDist (Function.update x' i (y' i)) y' < hammingDist x' y' := by
          have hsub : Finset.univ.filter (fun u : Fin n ↦ Function.update x' i (y' i) u ≠ y' u) ⊂
              Finset.univ.filter (fun u : Fin n ↦ x' u ≠ y' u) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, by simp⟩
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              by_cases hui : u = i
              · subst hui; simp at hu
              · simpa [Function.update_of_ne hui] using hu
          exact Finset.card_lt_card hsub
        obtain ⟨m2, hm2⟩ := ih (Function.update x' i (y' i)) y' (by omega)
        exact ⟨m1 + m2, hpow_step hm1 hm2⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨j, hrj, hij⟩ := hComp 0
    obtain ⟨σ, hσ⟩ := exists_ne (x 0)
    obtain ⟨m1, hm1⟩ := hupdate_reach j 0 hij hrj x σ
    obtain ⟨m2, hm2⟩ := hupdate_reach j 0 hij hrj (Function.update x 0 σ) (x 0)
    have hback : Function.update (Function.update x 0 σ) 0 (x 0) = x := by
      ext u; by_cases hu : u = 0 <;> simp [hu]
    have hm1_pos : 1 ≤ m1 := by
      rcases Nat.eq_zero_or_pos m1 with rfl | hpos
      · exfalso
        have hne : x ≠ Function.update x 0 σ := fun h ↦ hσ (by
          have := congr_fun h 0; simp only [Function.update_self] at this; exact this.symm)
        simp [Matrix.one_apply_ne hne] at hm1
      · exact hpos
    refine ⟨m1 + m2, by omega, ?_⟩
    rw [hback] at hm2
    exact hpow_step hm1 hm2
  · obtain ⟨m, hm⟩ := hreach0 x y
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [Matrix.one_apply_ne hxy] at hm
      · exact hpos
    exact ⟨m, hm_pos, hm⟩

/-- $n \times n$ killed random-walk Laplace matrix $\Delta$:
$\Delta(i, j) = c(i, j)$ for $i \ne j$ and $\Delta(i, i) = -r(i) - \sum_{k \ne i} c(i, k)$. -/
def cepLaplacian (n : ℕ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -r i - ∑ k ∈ Finset.univ.erase i, c i k else c i j

/-- Entrywise evaluation of `cepLaplacian`. -/
@[simp, grind =]
lemma cepLaplacian_apply (n : ℕ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (i j : Fin n) :
    cepLaplacian n c r i j =
      if i = j then -r i - ∑ k ∈ Finset.univ.erase i, c i k else c i j := rfl

/-- `-cepLaplacian` is Hermitian (symmetric) whenever `c` is symmetric. -/
lemma neg_cepLaplacian_isHermitian {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc_sym : ∀ i j, c i j = c j i) (r : Fin n → ℝ) :
    (-cepLaplacian n c r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, star_trivial, cepLaplacian_apply]
  split_ifs with h1 h2 h3
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rw [hc_sym j i]

/-- Dirichlet-form identity for `-cepLaplacian`:
$f \cdot (-\Delta f) = \sum_i r(i) f(i)^2 + \frac{1}{2} \sum_{i \ne j} c(i, j) (f(i) - f(j))^2$. -/
theorem neg_cepLaplacian_dotProduct_mulVec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc_sym : ∀ i j, c i j = c j i) (r f : Fin n → ℝ) :
    f ⬝ᵥ ((-cepLaplacian n c r) *ᵥ f) =
      ∑ i : Fin n, r i * f i ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then c i j * (f i - f j) ^ 2 else 0 := by
  have hL : f ⬝ᵥ ((-cepLaplacian n c r) *ᵥ f) =
      ∑ i : Fin n, r i * f i ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then c i j * f i * (f i - f j) else 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, cepLaplacian_apply]
    have hsplit (i : Fin n) :
        f i * ∑ j : Fin n, -(if i = j then -r i - ∑ k ∈ Finset.univ.erase i, c i k else c i j) *
          f j =
        r i * f i ^ 2 + ∑ j : Fin n, if i ≠ j then c i j * f i * (f i - f j) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          -(if i = j then -r i - ∑ k ∈ Finset.univ.erase i, c i k else c i j) * f j =
          ∑ j ∈ Finset.univ.erase i, -(c i j * f j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj).symm]; ring
      rw [hrest, Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_right_iff.mpr fun h ↦ absurd rfl h, zero_add]
      have hrest2 : ∑ j ∈ Finset.univ.erase i,
          (if i ≠ j then c i j * f i * (f i - f j) else 0) =
          ∑ j ∈ Finset.univ.erase i, (c i j * f i ^ 2 - c i j * f i * f j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.ne_of_mem_erase hj).symm h]; ring
      rw [hrest2, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hmul : f i * ∑ j ∈ Finset.univ.erase i, c i j * f j =
          ∑ j ∈ Finset.univ.erase i, c i j * f i * f j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [mul_add, mul_neg, hmul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f j * (f j - f i) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f i * (f i - f j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, hc_sym j i]
  rw [hL]
  congr 1
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * (f i - f j) ^ 2 else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f i * (f i - f j) else 0) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * (f i - f j) ^ 2 else 0)
          = (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f i * (f i - f j) else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f j * (f j - f i) else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then c i j * f i * (f i - f j) else 0) := by
            rw [hsym_sum, two_mul]
  rw [h2]; ring

/-- `-cepLaplacian` is strictly positive definite when `r` intersects every connected component
of `{c > 0}`. -/
theorem neg_cepLaplacian_posDef {n : ℕ} {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hc_nn : ∀ i j, 0 ≤ c i j) (hc_sym : ∀ i j, c i j = c j i) (hr_nn : ∀ i, 0 ≤ r i)
    (hComp : ∀ i : Fin n, ∃ j : Fin n, 0 < r j ∧
      Relation.ReflTransGen (fun u v ↦ 0 < c u v) i j) :
    (-cepLaplacian n c r).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨neg_cepLaplacian_isHermitian hc_sym r, fun f hf ↦ ?_⟩
  simp only [star_trivial]
  rw [neg_cepLaplacian_dotProduct_mulVec hc_sym r f]
  have h1 : 0 ≤ ∑ i : Fin n, r i * f i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nn i) (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j then c i j * (f i - f j) ^ 2 else 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact mul_nonneg (hc_nn i j) (sq_nonneg _); exact le_rfl])
  refine lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm fun h0 ↦ hf (funext fun i ↦ ?_))
  have hs1 : ∑ k : Fin n, r k * f k ^ 2 = 0 := by linarith
  have hs2 : ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then c a b * (f a - f b) ^ 2 else 0) = 0 := by
    linarith
  have hr_zero : ∀ j : Fin n, 0 < r j → f j = 0 := fun j hj ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      mul_nonneg (hr_nn k) (sq_nonneg (f k)))).mp hs1 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hr0 | hf0
    · exact absurd hr0 hj.ne'
    · exact sq_eq_zero_iff.mp hf0
  have hc_eq : ∀ u v : Fin n, 0 < c u v → f u = f v := fun u v huv ↦ by
    by_cases heq : u = v
    · subst heq; rfl
    · have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
        split_ifs <;> [exact mul_nonneg (hc_nn a b) (sq_nonneg _); exact le_rfl])).mp
        hs2 u (Finset.mem_univ u)
      have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ by
        split_ifs <;> [exact mul_nonneg (hc_nn u b) (sq_nonneg _); exact le_rfl])).mp
        hu v (Finset.mem_univ v)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hv
      rcases mul_eq_zero.mp hv with hc0 | hsq
      · exact absurd hc0 huv.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  obtain ⟨j, hrj, hij⟩ := hComp i
  have hconst : f i = f j := by
    induction hij using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hab _ ih => exact (hc_eq a b hab).trans ih
  exact hconst.trans (hr_zero j hrj)

/-- Tail survival probability $\mathbb{P}_i(T > t) = (e^{t \Delta} \mathbf{1})(i)$ of the killed
random walk on `Fin n` with generator `cepLaplacian n c r`. -/
noncomputable def cepKilledTail (n : ℕ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : ℝ :=
  (NormedSpace.exp (t • cepLaplacian n c r) *ᵥ fun _ : Fin n ↦ (1 : ℝ)) i

/-- Definitional unfolding of `cepKilledTail`. -/
lemma cepKilledTail_def (n : ℕ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    cepKilledTail n c r i t =
      (NormedSpace.exp (t • cepLaplacian n c r) *ᵥ fun _ : Fin n ↦ (1 : ℝ)) i := rfl

/-- Maximal survival probability $\max_{i \in [n]} \mathbb{P}_i(T > t)$ (`0` when `n = 0`). -/
noncomputable def cepMaxKilledTail (n : ℕ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (t : ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ cepKilledTail n c r i t
  else 0

private lemma hasSum_exp_series_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • A ^ m) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

/-- Spectral representation of the killed random-walk survival tail $\mathbb{P}_i(T > t)$ in
terms of the antitone eigenvalues $\lambda_0 \ge \cdots \ge \lambda_{n-1} > 0$ and orthonormal
eigenbasis $\phi_0, \ldots, \phi_{n-1}$ of $-\Delta$. -/
theorem cepKilledTail_eq_spectral {n : ℕ} {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hc_nn : ∀ i j, 0 ≤ c i j) (hc_sym : ∀ i j, c i j = c j i) (hr_nn : ∀ i, 0 ≤ r i)
    (hComp : ∀ i : Fin n, ∃ j : Fin n, 0 < r j ∧
      Relation.ReflTransGen (fun u v ↦ 0 < c u v) i j) :
    let hPD := neg_cepLaplacian_posDef hc_nn hc_sym hr_nn hComp
    let hSym : (Matrix.toEuclideanLin (-cepLaplacian n c r)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hPD.isHermitian
    let lam : Fin n → ℝ := hSym.eigenvalues finrank_euclideanSpace_fin
    let phi : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      hSym.eigenvectorBasis finrank_euclideanSpace_fin
    Antitone lam ∧ (∀ k : Fin n, 0 < lam k) ∧
      ∀ (i : Fin n) (t : ℝ), cepKilledTail n c r i t =
        ∑ k : Fin n, Real.exp (-lam k * t) * phi k i *
          ⟪phi k, WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))⟫ := by
  intro hPD hSym lam phi
  have heig_neg (k : Fin n) : (-cepLaplacian n c r) *ᵥ ⇑(phi k) = lam k • ⇑(phi k) := by
    have h1 := hSym.apply_eigenvectorBasis finrank_euclideanSpace_fin k
    have h2 : -(cepLaplacian n c r *ᵥ ⇑(phi k)) = lam k • ⇑(phi k) := by
      simpa [Matrix.toLpLin_apply, phi, lam] using congrArg WithLp.ofLp h1
    rwa [← Matrix.neg_mulVec] at h2
  refine ⟨hSym.eigenvalues_antitone finrank_euclideanSpace_fin, fun k ↦ ?_, fun i t ↦ ?_⟩
  · have hne : ⇑(phi k) ≠ (0 : Fin n → ℝ) := by
      intro h0
      have hnorm := phi.orthonormal.1 k
      have hzero : phi k = 0 := WithLp.ofLp_injective 2 h0
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hne
    simp only [star_trivial, heig_neg k, dotProduct_smul, smul_eq_mul] at hpos
    have hnn : 0 ≤ ⇑(phi k) ⬝ᵥ ⇑(phi k) :=
      Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (phi k a)
    exact pos_of_mul_pos_left hpos hnn
  · have heig_mul (k : Fin n) :
        cepLaplacian n c r *ᵥ ⇑(phi k) = (-lam k) • ⇑(phi k) := by
      have h2 := heig_neg k
      rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at h2
      simpa [neg_smul] using h2
    have hexp_mul (k : Fin n) :
        NormedSpace.exp (t • cepLaplacian n c r) *ᵥ ⇑(phi k) =
          Real.exp (-lam k * t) • ⇑(phi k) := by
      have hpow : ∀ m : ℕ, ((t • cepLaplacian n c r) ^ m) *ᵥ ⇑(phi k) =
          ((-lam k * t) ^ m) • ⇑(phi k) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, heig_mul k,
            Matrix.mulVec_smul, Matrix.mulVec_smul, ih, smul_smul, smul_smul]
          congr 1
          ring
      let evalVec : Matrix (Fin n) (Fin n) ℝ →+ (Fin n → ℝ) :=
        ⟨⟨fun A ↦ A *ᵥ ⇑(phi k), Matrix.zero_mulVec _⟩,
          fun A B ↦ Matrix.add_mulVec A B _⟩
      have hcont : Continuous evalVec :=
        continuous_pi fun a ↦ continuous_finsetSum Finset.univ fun b _ ↦
          (continuous_id.matrix_elem a b).mul continuous_const
      have hL : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * (-lam k * t) ^ m) • ⇑(phi k))
          (NormedSpace.exp (t • cepLaplacian n c r) *ᵥ ⇑(phi k)) := by
        refine ((hasSum_exp_series_mat (t • cepLaplacian n c r)).map evalVec hcont).congr_fun
          fun m ↦ ?_
        change _ = (((m.factorial : ℝ)⁻¹) • ((t • cepLaplacian n c r) ^ m)) *ᵥ ⇑(phi k)
        rw [Matrix.smul_mulVec, hpow m, smul_smul]
      have hR : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * (-lam k * t) ^ m) • ⇑(phi k))
          (Real.exp (-lam k * t) • ⇑(phi k)) := by
        have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-lam k * t)).smul_const
          ⇑(phi k)
        rw [← Real.exp_eq_exp_ℝ] at h0
        refine h0.congr_fun fun m ↦ ?_
        simp only [smul_eq_mul]
      exact hL.unique hR
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    have hrepr : (fun _ : Fin n ↦ (1 : ℝ)) = ∑ k : Fin n, ⟪phi k, ones⟫ • ⇑(phi k) := by
      have hsum := congrArg WithLp.ofLp (phi.sum_repr' ones)
      simpa [ones] using hsum.symm
    conv_lhs => rw [cepKilledTail_def, hrepr]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hexp_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, smul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isGeneratingSet_hamming_one (n : ℕ) [DecidableEq S] :
    IsGeneratingSet {p : Hamming (fun _ : Fin n ↦ S) × Hamming (fun _ : Fin n ↦ S) |
      hammingDist (Hamming.ofHamming p.1) (Hamming.ofHamming p.2) = 1} := by
  intro x y
  let x₀ : Fin n → S := Hamming.ofHamming x
  let y₀ : Fin n → S := Hamming.ofHamming y
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ x₀ i ≠ y₀ i
  let m := s.card
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let γ₀ : Fin (m + 1) → (Fin n → S) := fun k i ↦
    if ∃ a : Fin m, a.1 < k.1 ∧ (e a).1 = i then y₀ i else x₀ i
  let γ : Fin (m + 1) → Hamming (fun _ : Fin n ↦ S) := fun k ↦ Hamming.toHamming (γ₀ k)
  have hstep_hd (k : Fin m) : hammingDist (γ₀ k.castSucc) (γ₀ k.succ) = 1 := by
    simp only [hammingDist]
    rw [Finset.card_eq_one]
    refine ⟨(e k).1, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    dsimp only [γ₀]
    by_cases hik : i = (e k).1
    · subst hik
      have hA : ¬ ∃ a : Fin m, a.1 < k.castSucc.1 ∧ (e a).1 = (e k).1 := by
        rintro ⟨a, ha, he⟩; have := e.injective (Subtype.ext he); simp [this] at ha
      have hB : ∃ a : Fin m, a.1 < k.succ.1 ∧ (e a).1 = (e k).1 :=
        ⟨k, Nat.lt_succ_self _, rfl⟩
      simp only [hA, hB, ↓reduceIte, iff_true]
      exact (Finset.mem_filter.mp (e k).2).2
    · have hiff : (∃ a : Fin m, a.1 < k.castSucc.1 ∧ (e a).1 = i) ↔
          (∃ a : Fin m, a.1 < k.succ.1 ∧ (e a).1 = i) := by
        constructor <;> rintro ⟨a, ha, he⟩
        · exact ⟨a, ha.trans (Nat.lt_succ_self _), he⟩
        · have hak : a ≠ k := fun h ↦ hik (by rw [← he, h])
          exact ⟨a, lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (Fin.val_ne_of_ne hak), he⟩
      by_cases h : ∃ a : Fin m, a.1 < k.castSucc.1 ∧ (e a).1 = i
      · have h' : ∃ a : Fin m, a.1 < k.succ.1 ∧ (e a).1 = i := hiff.mp h
        simp only [h, h', ↓reduceIte, ne_eq, not_true_eq_false, hik]
      · have h' : ¬ ∃ a : Fin m, a.1 < k.succ.1 ∧ (e a).1 = i := mt hiff.mpr h
        simp only [h, h', ↓reduceIte, ne_eq, not_true_eq_false, hik]
  refine ⟨m, γ, ?_, ?_, fun k ↦ by simpa [γ] using hstep_hd k, ?_⟩
  · apply Hamming.ofHamming.injective
    funext i
    simp [γ, γ₀, x₀]
  · apply Hamming.ofHamming.injective
    funext i
    change (if ∃ a : Fin m, a.1 < (Fin.last m).1 ∧ (e a).1 = i then y₀ i else x₀ i) = y₀ i
    by_cases hxy : x₀ i = y₀ i
    · split_ifs
      · rfl
      · exact hxy
    · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxy⟩
      let a := e.symm ⟨i, hi⟩
      have hB : ∃ a : Fin m, a.1 < (Fin.last m).1 ∧ (e a).1 = i := ⟨a, a.2, by simp [a]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h]
  · have hstep (k : Fin m) : dist (γ k.castSucc) (γ k.succ) = 1 := by
      rw [Hamming.dist_eq_hammingDist]
      simp only [γ, Hamming.ofHamming_toHamming, hstep_hd k, Nat.cast_one]
    simp_rw [hstep, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [Hamming.dist_eq_hammingDist]
    rfl

/-- Off-diagonal transition rates for the joint exchange + joint refresh coupling of two Colored
Exclusion Processes on `(Fin n → S) × (Fin n → S)`. -/
def cepPairOffDiag [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ) (c : Fin n → Fin n → ℝ)
    (r : Fin n → ℝ) (u v : (Fin n → S) × (Fin n → S)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ v = (u.1 ∘ Equiv.swap i j, u.2 ∘ Equiv.swap i j) then c i j else 0) +
  (∑ i : Fin n, ∑ σ : S,
    if v = (Function.update u.1 i σ, Function.update u.2 i σ) then r i * ν σ else 0)

/-- Coupled Markov generator on `(Fin n → S) × (Fin n → S)` for the Colored Exclusion Process. -/
noncomputable def cepPairGenerator [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    Matrix ((Fin n → S) × (Fin n → S)) ((Fin n → S) × (Fin n → S)) ℝ :=
  jumpRateMatrix (cepPairOffDiag n ν c r)

private lemma cepPairGenerator_isMarkovGenerator [Fintype S] [DecidableEq S] {n : ℕ} {ν : S → ℝ}
    {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ} (hν_nn : ∀ s, 0 ≤ ν s)
    (hc_nn : ∀ i j, 0 ≤ c i j) (hr_nn : ∀ i, 0 ≤ r i) :
    (cepPairGenerator n ν c r).IsMarkovGenerator := by
  rw [cepPairGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro u v _
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun σ _ ↦ ?_)
  · split_ifs <;> [exact hc_nn i j; exact le_rfl]
  · split_ifs <;> [exact mul_nonneg (hr_nn i) (hν_nn σ); exact le_rfl]

private lemma cepPairGenerator_closed [Fintype S] [DecidableEq S] {n : ℕ} (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    ∀ u ∈ {p : (Fin n → S) × (Fin n → S) | hammingDist p.1 p.2 ≤ 1},
      ∀ v ∉ {p : (Fin n → S) × (Fin n → S) | hammingDist p.1 p.2 ≤ 1},
      cepPairGenerator n ν c r u v = 0 := by
  intro u hu v hv
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [cepPairGenerator, jumpRateMatrix_of_ne _ hne]
  simp only [Set.mem_ofPred_eq, not_le] at hv hu
  dsimp [cepPairOffDiag]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_add]
  · intro i _
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    split_ifs with h
    · exfalso
      have hhd : hammingDist (Function.update u.1 i σ) (Function.update u.2 i σ) ≤
          hammingDist u.1 u.2 := by
        refine Finset.card_le_card fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_cases hki : k = i
        · subst hki; simp at hk
        · simpa [Function.update_of_ne hki] using hk
      rw [h] at hv; dsimp only at hv; omega
    · rfl
  · intro i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exfalso
      have hhd : hammingDist (u.1 ∘ Equiv.swap i j) (u.2 ∘ Equiv.swap i j) =
          hammingDist u.1 u.2 := by
        simp only [hammingDist]
        exact Finset.card_bij (fun k _ ↦ Equiv.swap i j k)
          (fun k hk ↦ by simpa using hk)
          (fun a _ b _ hab ↦ (Equiv.swap i j).injective hab)
          (fun b hb ↦ ⟨Equiv.swap i j b, by simpa using hb, by simp⟩)
      rw [h.2] at hv; dsimp only at hv; omega
    · rfl

private lemma cepPairOffDiag_proj_fst [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (x y x' : Fin n → S) :
    (∑ v : (Fin n → S) × (Fin n → S),
        if v.1 = x' then cepPairOffDiag n ν c r (x, y) v else 0) =
      cepOffDiag n ν c r x x' := by
  have hsplit (v : (Fin n → S) × (Fin n → S)) :
      (if v.1 = x' then cepPairOffDiag n ν c r (x, y) v else 0) =
        (if v.1 = x' then ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ v = (x ∘ Equiv.swap i j, y ∘ Equiv.swap i j) then c i j else 0 else 0) +
        (if v.1 = x' then ∑ i : Fin n, ∑ σ : S,
          if v = (Function.update x i σ, Function.update y i σ) then r i * ν σ else 0 else 0) := by
    dsimp [cepPairOffDiag]; split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  dsimp [cepOffDiag]
  congr 1
  · have hs : ∀ v : (Fin n → S) × (Fin n → S), (if v.1 = x' then
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ v = (x ∘ Equiv.swap i j, y ∘ Equiv.swap i j) then c i j else 0 else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if v = (x ∘ Equiv.swap i j, y ∘ Equiv.swap i j) then
            (if i < j ∧ x' = x ∘ Equiv.swap i j then c i j else 0) else 0 := fun v ↦ by
      by_cases hv : v.1 = x'
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
        refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_).symm
        split_ifs with h1 h2 <;> simp_all
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_ite_eq']
  · have hs : ∀ v : (Fin n → S) × (Fin n → S), (if v.1 = x' then
        ∑ i : Fin n, ∑ σ : S,
          if v = (Function.update x i σ, Function.update y i σ) then r i * ν σ else 0 else 0) =
        ∑ i : Fin n, ∑ σ : S,
          if v = (Function.update x i σ, Function.update y i σ) then
            (if x' = Function.update x i σ then r i * ν σ else 0) else 0 := fun v ↦ by
      by_cases hv : v.1 = x'
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
        refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_).symm
        split_ifs with h1 h2 <;> simp_all
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hx_upd : x' = Function.update x i (x' i)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_upd h, Finset.sum_eq_single (x' i)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_upd h]
      · intro σ _ hσ
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h, Function.update_self]) hσ
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_upd]
      exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by
        rw [h, Function.update_self]) hx_upd

private lemma cepPairGenerator_intertwine [Fintype S] [DecidableEq S] (n : ℕ) (ν : S → ℝ)
    (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    cepPairGenerator n ν c r * detKernel (R := ℝ) Prod.fst =
      detKernel (R := ℝ) Prod.fst * cepGenerator n ν c r ∧
    cepPairGenerator n ν c r * detKernel (R := ℝ) Prod.snd =
      detKernel (R := ℝ) Prod.snd * cepGenerator n ν c r := by
  refine ⟨detKernel_eq_of_offDiag Prod.fst (sum_jumpRateMatrix_row _) (sum_cepGenerator_row _ _ _ _)
      fun u x' hx' ↦ ?_,
    detKernel_eq_of_offDiag Prod.snd (sum_jumpRateMatrix_row _) (sum_cepGenerator_row _ _ _ _)
      fun u y' hy' ↦ ?_⟩
  · have hsum : (∑ v : (Fin n → S) × (Fin n → S),
        if v.1 = x' then cepPairGenerator n ν c r u v else 0) =
        ∑ v : (Fin n → S) × (Fin n → S),
          if v.1 = x' then cepPairOffDiag n ν c r u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hx' (by rw [h, hv]))
        · rfl
    rw [hsum, cepGenerator_of_ne _ _ _ _ hx'.symm]
    exact cepPairOffDiag_proj_fst n ν c r u.1 u.2 x'
  · have hswap_sum : (∑ v : (Fin n → S) × (Fin n → S),
        if v.2 = y' then cepPairGenerator n ν c r u v else 0) =
        ∑ v : (Fin n → S) × (Fin n → S),
          if v.1 = y' then cepPairOffDiag n ν c r (u.2, u.1) v else 0 := by
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun v ↦ ?_
      have hsym_off : cepPairOffDiag n ν c r u v =
          cepPairOffDiag n ν c r (u.2, u.1) v.swap := by
        simp only [cepPairOffDiag]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        · simp [Prod.ext_iff, and_comm]
        · simp [Prod.ext_iff, and_comm]
      by_cases hv : v.2 = y'
      · have hne : u ≠ v := fun h ↦ hy' (by rw [h, hv])
        simp only [Equiv.prodComm_apply, Prod.fst_swap, hv, ↓reduceIte]
        rw [cepPairGenerator, jumpRateMatrix_of_ne _ hne, hsym_off]
      · simp [hv]
    rw [hswap_sum, cepGenerator_of_ne _ _ _ _ hy'.symm]
    exact cepPairOffDiag_proj_fst n ν c r u.2 u.1 y'

/-- Non-negative sectional curvature of the Colored Exclusion semigroup on
`Hamming (fun _ : Fin n ↦ S)`. -/
theorem cep_hasNonnegSectionalCurvature [Fintype S] [DecidableEq S] {n : ℕ} {ν : S → ℝ}
    {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hν_nn : ∀ s, 0 ≤ ν s) (hc_nn : ∀ i j, 0 ≤ c i j) (hr_nn : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegSectionalCurvature
      (NormedSpace.exp (t • cepGenerator n ν c r) :
        Matrix (Hamming (fun _ : Fin n ↦ S)) (Hamming (fun _ : Fin n ↦ S)) ℝ) := by
  let L := cepGenerator n ν c r
  have hQ := cepPairGenerator_isMarkovGenerator hν_nn hc_nn hr_nn
  have hL := isMarkovGenerator_cepGenerator hν_nn hc_nn hr_nn
  have hInt := cepPairGenerator_intertwine n ν c r
  have hPt : IsStochasticMatrix
      (NormedSpace.exp (t • L) :
        Matrix (Hamming (fun _ : Fin n ↦ S)) (Hamming (fun _ : Fin n ↦ S)) ℝ) :=
    Matrix.isStochasticMatrix_exp_smul hL ht
  refine hasNonnegSectionalCurvature_of_isGeneratingSet hPt (isGeneratingSet_hamming_one n)
    fun x y hxy ↦ ?_
  change hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) = 1 at hxy
  let Sset : Set ((Fin n → S) × (Fin n → S)) := {p | hammingDist p.1 p.2 ≤ 1}
  let z : (Fin n → S) × (Fin n → S) := (Hamming.ofHamming x, Hamming.ofHamming y)
  have hz : z ∈ Sset := le_of_eq hxy
  refine ⟨pushforwardCoupling (cepPairGenerator n ν c r)
      (fun p ↦ Hamming.toHamming p.1) (fun p ↦ Hamming.toHamming p.2) z t,
    exp_smul_coupling_of_intertwine hQ
      (fun p ↦ Hamming.toHamming p.1) (fun p ↦ Hamming.toHamming p.2) hInt.1 hInt.2 z ht,
    fun x' y' hgt ↦ ?_⟩
  simp only [pushforwardCoupling_apply]
  refine Finset.sum_eq_zero fun z' _ ↦ ?_
  split_ifs with hp
  · by_cases hz' : z' ∈ Sset
    · exfalso
      have h1 : (dist x' y' : ℝ) ≤ 1 := by
        rw [Hamming.dist_eq_hammingDist]
        change (hammingDist (Hamming.ofHamming x') (Hamming.ofHamming y') : ℝ) ≤ 1
        have hp1 : z'.1 = Hamming.ofHamming x' := hp.1
        have hp2 : z'.2 = Hamming.ofHamming y' := hp.2
        rw [← hp1, ← hp2]
        exact_mod_cast hz'
      have h2 : (dist x y : ℝ) = 1 := by
        rw [Hamming.dist_eq_hammingDist, hxy, Nat.cast_one]
      linarith
    · exact exp_smul_apply_eq_zero_of_closed (cepPairGenerator_closed ν c r) hz hz' t
  · rfl

private lemma cepPairGenerator_intertwine_laplacian [Fintype S] [DecidableEq S] {n : ℕ}
    {ν : S → ℝ} (hν_sum : ∑ s : S, ν s = 1) {c : Fin n → Fin n → ℝ}
    (hc_sym : ∀ i j, c i j = c j i) (r : Fin n → ℝ) :
    let M : Matrix ((Fin n → S) × (Fin n → S)) (Fin n) ℝ :=
      Matrix.of fun p i ↦ if p.1 i ≠ p.2 i then 1 else 0
    ∀ u ∈ {p : (Fin n → S) × (Fin n → S) | hammingDist p.1 p.2 ≤ 1}, ∀ j : Fin n,
      (cepPairGenerator n ν c r * M) u j = (M * cepLaplacian n c r) u j := by
  intro M u hu j
  by_cases heq : u.1 = u.2
  · have hM0 : ∀ a : Fin n, M u a = 0 := fun a ↦ by simp [M, heq]
    have hR : (M * cepLaplacian n c r) u j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [hM0 a, zero_mul]
    have hL : (cepPairGenerator n ν c r * M) u j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hveq : v.1 = v.2
      · simp [M, hveq]
      · have hne : u ≠ v := fun h ↦ hveq (by rw [← h, heq])
        have h0 : cepPairGenerator n ν c r u v = 0 := by
          rw [cepPairGenerator, jumpRateMatrix_of_ne _ hne]
          dsimp [cepPairOffDiag]
          rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_add]
          · intro i _
            refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
            exact absurd (by rw [h, heq]) hveq
          · intro i _
            refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
            exact absurd (by rw [h.2, heq]) hveq
        rw [h0, zero_mul]
    rw [hL, hR]
  · have hhd1 : hammingDist u.1 u.2 = 1 := by
      have hpos : 0 < hammingDist u.1 u.2 := hammingDist_pos.mpr heq
      have hle : hammingDist u.1 u.2 ≤ 1 := hu
      omega
    rw [hammingDist, Finset.card_eq_one] at hhd1
    obtain ⟨i₀, hi₀⟩ := hhd1
    have hdiff : ∀ a : Fin n, u.1 a ≠ u.2 a ↔ a = i₀ := fun a ↦ by
      simpa using Finset.ext_iff.mp hi₀ a
    have hR_eq : (M * cepLaplacian n c r) u j = cepLaplacian n c r i₀ j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp [M, (hdiff i₀).mpr rfl]
      · intro a _ ha
        have hMa : M u a = 0 := by simp [M, hdiff a, ha]
        rw [hMa, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hR_eq]
    have hL_off : ∀ k : Fin n, k ≠ i₀ →
        (cepPairGenerator n ν c r * M) u k = cepLaplacian n c r i₀ k := by
      intro k hk
      have hMuk0 : M u k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd ((hdiff k).mp h) hk
      rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        hMuk0, mul_zero, zero_add]
      have hterm : ∑ v ∈ Finset.univ.erase u, cepPairGenerator n ν c r u v * M v k =
          ∑ v : (Fin n → S) × (Fin n → S), cepPairOffDiag n ν c r u v * M v k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hMuk0, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun v hv ↦ by
          rw [cepPairGenerator, jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hv).symm]
      rw [hterm]
      dsimp [cepPairOffDiag]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hrefresh : ∑ v : (Fin n → S) × (Fin n → S),
          (∑ i : Fin n, ∑ σ : S,
            if v = (Function.update u.1 i σ, Function.update u.2 i σ) then r i * ν σ else 0) *
            M v k = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        by_cases hv : v = (Function.update u.1 i σ, Function.update u.2 i σ)
        · subst hv
          by_cases hM : (Function.update u.1 i σ) k ≠ (Function.update u.2 i σ) k
          · exfalso
            by_cases hki : k = i
            · subst hki; simp at hM
            · simp only [Function.update_of_ne hki] at hM
              exact hk ((hdiff k).mp hM)
          · simp [M, hM]
        · simp [hv]
      rw [hrefresh, add_zero]
      have hexch : ∑ v : (Fin n → S) × (Fin n → S),
          (∑ a : Fin n, ∑ b : Fin n,
            if a < b ∧ v = (u.1 ∘ Equiv.swap a b, u.2 ∘ Equiv.swap a b) then c a b else 0) *
            M v k = c i₀ k := by
        have hswap_sum : ∀ a b : Fin n,
            (∑ v : (Fin n → S) × (Fin n → S),
              (if a < b ∧ v = (u.1 ∘ Equiv.swap a b, u.2 ∘ Equiv.swap a b) then c a b else 0) *
                M v k) =
            if a < b ∧ Equiv.swap a b k = i₀ then c a b else 0 := fun a b ↦ by
          by_cases hab : a < b
          · simp_rw [hab, true_and, ite_mul, zero_mul]
            rw [Finset.sum_eq_single (u.1 ∘ Equiv.swap a b, u.2 ∘ Equiv.swap a b)]
            · simp only [↓reduceIte, M, Matrix.of_apply, Function.comp_apply, ne_eq, hdiff]
              split_ifs <;> simp
            · intro v _ hv; simp [hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hab]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h1 : ∀ a : Fin n, ∑ v : (Fin n → S) × (Fin n → S), (∑ b : Fin n,
            (if a < b ∧ v = (u.1 ∘ Equiv.swap a b, u.2 ∘ Equiv.swap a b) then c a b else 0) *
              M v k) =
            ∑ b : Fin n, if a < b ∧ Equiv.swap a b k = i₀ then c a b else 0 := fun a ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ hswap_sum a b
        simp_rw [h1]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single i₀]
            · simp [hlt, hc_sym k i₀]
            · intro b _ hb
              simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun ⟨hab, hsw⟩ ↦ ?_
            by_cases hkb : k = b
            · subst hkb
              have h1 : a = i₀ := by simpa [Equiv.swap_apply_right] using hsw
              subst h1; exact False.elim (lt_asymm hlt hab)
            · have h1 : k = i₀ := by
                simpa [Equiv.swap_apply_of_ne_of_ne ha.symm hkb] using hsw
              exact absurd h1 hk
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single k]
            · simp [hgt]
            · intro b _ hb
              have hne_sw : Equiv.swap i₀ b k ≠ i₀ := by
                rw [Equiv.swap_apply_of_ne_of_ne hk (Ne.symm hb)]
                exact hk
              simp [hne_sw]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun ⟨hab, hsw⟩ ↦ ?_
            by_cases hka : k = a
            · subst hka
              have h1 : b = i₀ := by simpa [Equiv.swap_apply_left] using hsw
              subst h1; exact False.elim (lt_asymm hgt hab)
            · by_cases hkb : k = b
              · subst hkb
                have h1 : a = i₀ := by simpa [Equiv.swap_apply_right] using hsw
                exact absurd h1 ha
              · have h1 : k = i₀ := by
                  simpa [Equiv.swap_apply_of_ne_of_ne hka hkb] using hsw
                exact absurd h1 hk
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hexch]
      simp [hk.symm]
    by_cases hji : j = i₀
    · subst hji
      have htot_L : ∑ k : Fin n, (cepPairGenerator n ν c r * M) u k = -r j := by
        have hM_sum (v : (Fin n → S) × (Fin n → S)) :
            ∑ k : Fin n, M v k = (hammingDist v.1 v.2 : ℝ) := by
          simp only [M, Matrix.of_apply, Finset.sum_boole, hammingDist]
        have hhd_u : (hammingDist u.1 u.2 : ℝ) = 1 := by
          have h1 : hammingDist u.1 u.2 = 1 := by
            rw [hammingDist, Finset.card_eq_one]; exact ⟨j, hi₀⟩
          rw [h1, Nat.cast_one]
        calc
          ∑ k : Fin n, (cepPairGenerator n ν c r * M) u k
              = ∑ v : (Fin n → S) × (Fin n → S),
                  cepPairGenerator n ν c r u v * ∑ k : Fin n, M v k := by
                simp_rw [Matrix.mul_apply]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ v : (Fin n → S) × (Fin n → S),
                  cepPairGenerator n ν c r u v * (hammingDist v.1 v.2 : ℝ) :=
                Finset.sum_congr rfl fun v _ ↦ by rw [hM_sum]
          _ = ∑ v ∈ Finset.univ.erase u, cepPairOffDiag n ν c r u v *
                  ((hammingDist v.1 v.2 : ℝ) - 1) := by
                have hrow : ∑ v : (Fin n → S) × (Fin n → S),
                    cepPairGenerator n ν c r u v * 1 = 0 := by
                  simp [cepPairGenerator, sum_jumpRateMatrix_row]
                rw [← sub_zero (∑ v, cepPairGenerator n ν c r u v * (hammingDist v.1 v.2 : ℝ)),
                  ← hrow, ← Finset.sum_sub_distrib,
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hhd_u]
                simp only [sub_self, zero_add]
                exact Finset.sum_congr rfl fun v hv ↦ by
                  rw [cepPairGenerator, jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hv).symm,
                    mul_sub, mul_one]
          _ = ∑ v : (Fin n → S) × (Fin n → S), cepPairOffDiag n ν c r u v *
                  ((hammingDist v.1 v.2 : ℝ) - 1) := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hhd_u, sub_self,
                  mul_zero, zero_add]
          _ = -r j := by
                dsimp [cepPairOffDiag]
                simp_rw [add_mul, Finset.sum_add_distrib]
                have hexch0 : ∑ v : (Fin n → S) × (Fin n → S),
                    (∑ a : Fin n, ∑ b : Fin n,
                      if a < b ∧ v = (u.1 ∘ Equiv.swap a b, u.2 ∘ Equiv.swap a b) then
                        c a b else 0) * ((hammingDist v.1 v.2 : ℝ) - 1) = 0 := by
                  refine Finset.sum_eq_zero fun v _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_eq_zero fun a _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_eq_zero fun b _ ↦ ?_
                  split_ifs with h
                  · have hhd_v : hammingDist v.1 v.2 = 1 := by
                      rw [h.2]
                      have heq_hd : hammingDist (u.1 ∘ Equiv.swap a b) (u.2 ∘ Equiv.swap a b) =
                          hammingDist u.1 u.2 := by
                        simp only [hammingDist]
                        exact Finset.card_bij (fun k _ ↦ Equiv.swap a b k)
                          (fun k hk ↦ by simpa using hk)
                          (fun c₁ _ c₂ _ hc ↦ (Equiv.swap a b).injective hc)
                          (fun d hd ↦ ⟨Equiv.swap a b d, by simpa using hd, by simp⟩)
                      rw [heq_hd, hammingDist, Finset.card_eq_one]; exact ⟨j, hi₀⟩
                    simp [hhd_v]
                  · exact zero_mul _
                have href : ∑ v : (Fin n → S) × (Fin n → S),
                    (∑ i : Fin n, ∑ σ : S,
                      if v = (Function.update u.1 i σ, Function.update u.2 i σ) then
                        r i * ν σ else 0) * ((hammingDist v.1 v.2 : ℝ) - 1) = -r j := by
                  have hterm (i : Fin n) (σ : S) :
                      ((hammingDist (Function.update u.1 i σ) (Function.update u.2 i σ) : ℝ) -
                        1) = if i = j then -1 else 0 := by
                    by_cases hij : i = j
                    · subst hij
                      have heq_f : Function.update u.1 i σ = Function.update u.2 i σ := by
                        ext k
                        by_cases hk : k = i
                        · subst hk; simp
                        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
                          by_contra hne
                          exact hk ((hdiff k).mp hne)
                      simp [heq_f, hammingDist_self]
                    · have h1 :
                          hammingDist (Function.update u.1 i σ) (Function.update u.2 i σ) = 1 := by
                        simp only [hammingDist]
                        rw [Finset.card_eq_one]
                        refine ⟨j, ?_⟩
                        ext k
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_singleton]
                        by_cases hki : k = i
                        · subst hki; simp [hij]
                        · simp [Function.update_of_ne hki, hdiff k]
                      simp [h1, hij]
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_comm]
                  have h1 (i : Fin n) : ∑ v : (Fin n → S) × (Fin n → S), (∑ σ : S,
                      (if v = (Function.update u.1 i σ, Function.update u.2 i σ) then
                        r i * ν σ else 0) * ((hammingDist v.1 v.2 : ℝ) - 1)) =
                      ∑ σ : S, (if i = j then -(r i * ν σ) else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ ↦ ?_
                    simp_rw [ite_mul, zero_mul]
                    rw [Finset.sum_eq_single (Function.update u.1 i σ, Function.update u.2 i σ)]
                    · simp [hterm i σ]
                    · intro v _ hv
                      exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
                    · intro h; exact absurd (Finset.mem_univ _) h
                  simp_rw [h1]
                  rw [Finset.sum_eq_single j]
                  · simp only [↓reduceIte, Finset.sum_neg_distrib, ← Finset.mul_sum, hν_sum,
                      mul_one]
                  · intro i _ hi; simp [hi]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hexch0, zero_add, href]
      have htot_R : ∑ k : Fin n, cepLaplacian n c r j k = -r j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), cepLaplacian_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hrest : ∑ k ∈ Finset.univ.erase j, cepLaplacian n c r j k =
            ∑ k ∈ Finset.univ.erase j, c j k :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [cepLaplacian_apply, ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.ne_of_mem_erase hk).symm]
        rw [hrest]
        ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at htot_L htot_R
      have hrest : ∑ k ∈ Finset.univ.erase j, (cepPairGenerator n ν c r * M) u k =
          ∑ k ∈ Finset.univ.erase j, cepLaplacian n c r j k :=
        Finset.sum_congr rfl fun k hk ↦ hL_off k (Finset.ne_of_mem_erase hk)
      linarith
    · exact hL_off j hji

/-- Entropic contraction for the Colored Exclusion Process: for any Colored Exclusion Process with
reversible product measure $\pi = \nu^{\otimes n}$ ($\nu > 0$) and symmetric exchange rates $c$,
$H(\mu P_t \mid \pi) \le (\max_{i \in [n]} \mathbb{P}_i(T > t)) \, H(\mu \mid \pi)$
for every initial distribution $\mu$ and every $t \ge 0$. -/
theorem cep_relEntropy_le [Fintype S] [DecidableEq S] {n : ℕ} {ν : S → ℝ}
    {c : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hν : IsProbDist ν) (hν_pos : ∀ s, 0 < ν s)
    (hc_nn : ∀ i j, 0 ≤ c i j) (hc_sym : ∀ i j, c i j = c j i)
    (hr_nn : ∀ i, 0 ≤ r i) {t : ℝ} (ht : 0 ≤ t) {μ : (Fin n → S) → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • cepGenerator n ν c r)) (cepStationary n ν) ≤
      cepMaxKilledTail n c r t * relEntropy μ (cepStationary n ν) := by
  let L := cepGenerator n ν c r
  let π := cepStationary n ν
  have hL := isMarkovGenerator_cepGenerator (fun s ↦ (hν_pos s).le) hc_nn hr_nn
  have hπ_prob := isProbDist_cepStationary n hν
  have hπ_pos : ∀ x : Fin n → S, 0 < π x := cepStationary_pos hν_pos
  have hrev := cep_isReversibleMeasure n ν c r
  have hstat := cep_vecMul_eq_zero (fun s ↦ (hν_pos s).le) hc_nn hr_nn
  let LH : Matrix (Hamming (fun _ : Fin n ↦ S)) (Hamming (fun _ : Fin n ↦ S)) ℝ := L
  let πH : Hamming (fun _ : Fin n ↦ S) → ℝ := fun x ↦ π (Hamming.ofHamming x)
  let μH : Hamming (fun _ : Fin n ↦ S) → ℝ := fun x ↦ μ (Hamming.ofHamming x)
  let Pt : Matrix (Hamming (fun _ : Fin n ↦ S)) (Hamming (fun _ : Fin n ↦ S)) ℝ :=
    NormedSpace.exp (t • LH)
  have hπ_probH : IsProbDist πH :=
    ⟨fun x ↦ hπ_prob.nonneg _,
      (Fintype.sum_equiv Hamming.ofHamming _ _ fun _ ↦ rfl).trans hπ_prob.sum_eq_one⟩
  have hπ_posH : ∀ x, 0 < πH x := fun x ↦ hπ_pos (Hamming.ofHamming x)
  have hμH : IsProbDist μH :=
    ⟨fun x ↦ hμ.nonneg _,
      (Fintype.sum_equiv Hamming.ofHamming _ _ fun _ ↦ rfl).trans hμ.sum_eq_one⟩
  have hstatH : πH ᵥ* LH = 0 := by
    ext y
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    exact (Fintype.sum_equiv (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) _ _
      fun _ ↦ rfl).trans (congrFun hstat (Hamming.ofHamming y))
  have hPt : IsStochasticMatrix Pt := Matrix.isStochasticMatrix_exp_smul hL ht
  have hPt_stat : IsStationaryMeasure Pt πH :=
    (isStationaryMeasure_iff _ _).mpr (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstatH t)
  have hL_adj : adjointMatrix LH πH = LH := by
    ext x y
    rw [adjointMatrix_apply]
    have hxy : πH x * LH x y = πH y * LH y x := hrev (Hamming.ofHamming x) (Hamming.ofHamming y)
    have hx : πH x ≠ 0 := (hπ_posH x).ne'
    calc
      (πH x)⁻¹ * LH y x * πH y = (πH x)⁻¹ * (πH y * LH y x) := by ring
      _ = (πH x)⁻¹ * (πH x * LH x y) := by rw [← hxy]
      _ = LH x y := inv_mul_cancel_left₀ hx (LH x y)
  have hPt_adj : adjointMatrix Pt πH = Pt := by
    change adjointMatrix (NormedSpace.exp (t • LH)) πH = NormedSpace.exp (t • LH)
    rw [adjointMatrix_exp_smul LH (fun x ↦ (hπ_posH x).ne') t, hL_adj]
  have hSec : HasNonnegSectionalCurvature (adjointMatrix Pt πH) := by
    rw [hPt_adj]
    exact cep_hasNonnegSectionalCurvature (fun s ↦ (hν_pos s).le) hc_nn hr_nn ht
  have hGC : HasGeometricContraction Pt (1 - cepMaxKilledTail n c r t) := by
    refine hasGeometricContraction_of_isGeneratingSet hPt (isGeneratingSet_hamming_one n)
      fun x y hxy ↦ ?_
    change hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) = 1 at hxy
    have hdist_xy : dist x y = 1 := by
      rw [Hamming.dist_eq_hammingDist, hxy, Nat.cast_one]
    rw [sub_sub_cancel, hdist_xy, mul_one]
    have hQ := cepPairGenerator_isMarkovGenerator (fun s ↦ (hν_pos s).le) hc_nn hr_nn
    have hInt := cepPairGenerator_intertwine n ν c r
    let z : (Fin n → S) × (Fin n → S) := (Hamming.ofHamming x, Hamming.ofHamming y)
    let Γ : Matrix (Hamming (fun _ : Fin n ↦ S)) (Hamming (fun _ : Fin n ↦ S)) ℝ :=
      pushforwardCoupling (cepPairGenerator n ν c r)
        (fun p ↦ Hamming.toHamming p.1) (fun p ↦ Hamming.toHamming p.2) z t
    have hΓ : IsCouplingMatrix Γ (Pt x) (Pt y) :=
      exp_smul_coupling_of_intertwine hQ
        (fun p ↦ Hamming.toHamming p.1) (fun p ↦ Hamming.toHamming p.2) hInt.1 hInt.2 z ht
    refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hPt x) (isProbDist_row hPt y)
      hΓ).trans ?_
    dsimp only [Γ]
    rw [sum_pushforwardCoupling_mul]
    let M : Matrix ((Fin n → S) × (Fin n → S)) (Fin n) ℝ :=
      Matrix.of fun p i ↦ if p.1 i ≠ p.2 i then 1 else 0
    let Sset : Set ((Fin n → S) × (Fin n → S)) := {p | hammingDist p.1 p.2 ≤ 1}
    have hz : z ∈ Sset := le_of_eq hxy
    have hInt_M := cepPairGenerator_intertwine_laplacian hν.sum_eq_one hc_sym r
    have hM_exp : ∀ j : Fin n,
        (NormedSpace.exp (t • cepPairGenerator n ν c r) * M) z j =
          (M * NormedSpace.exp (t • cepLaplacian n c r)) z j := fun j ↦
      exp_smul_mul_eq_on_closed (cepPairGenerator_closed ν c r) M (cepLaplacian n c r) hInt_M hz j t
    have hhd_pull : ∑ v : (Fin n → S) × (Fin n → S),
        NormedSpace.exp (t • cepPairGenerator n ν c r) z v *
          dist (Hamming.toHamming v.1) (Hamming.toHamming v.2) =
        ((M * NormedSpace.exp (t • cepLaplacian n c r)) *ᵥ fun _ : Fin n ↦ (1 : ℝ)) z := by
      have h1 : ∑ v : (Fin n → S) × (Fin n → S),
          NormedSpace.exp (t • cepPairGenerator n ν c r) z v *
            dist (Hamming.toHamming v.1) (Hamming.toHamming v.2) =
          ∑ v : (Fin n → S) × (Fin n → S),
            NormedSpace.exp (t • cepPairGenerator n ν c r) z v * ∑ j : Fin n, M v j := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        rw [Hamming.dist_eq_hammingDist]
        simp only [Hamming.ofHamming_toHamming, hammingDist, M, Matrix.of_apply, Finset.sum_boole]
        congr 2
      rw [h1]
      calc
        ∑ v : (Fin n → S) × (Fin n → S),
            NormedSpace.exp (t • cepPairGenerator n ν c r) z v * ∑ j : Fin n, M v j
            = ∑ j : Fin n, (NormedSpace.exp (t • cepPairGenerator n ν c r) * M) z j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
        _ = ∑ j : Fin n, (M * NormedSpace.exp (t • cepLaplacian n c r)) z j :=
              Finset.sum_congr rfl fun j _ ↦ hM_exp j
        _ = ((M * NormedSpace.exp (t • cepLaplacian n c r)) *ᵥ fun _ : Fin n ↦ (1 : ℝ)) z := by
              simp [Matrix.mulVec, dotProduct]
    have hhd1 : hammingDist z.1 z.2 = 1 := hxy
    rw [hammingDist, Finset.card_eq_one] at hhd1
    obtain ⟨i₀, hi₀⟩ := hhd1
    have hdiff : ∀ a : Fin n, z.1 a ≠ z.2 a ↔ a = i₀ := fun a ↦ by
      simpa using Finset.ext_iff.mp hi₀ a
    rw [hhd_pull, ← Matrix.mulVec_mulVec]
    have hres : (M *ᵥ (NormedSpace.exp (t • cepLaplacian n c r) *ᵥ fun _ : Fin n ↦ (1 : ℝ))) z =
        cepKilledTail n c r i₀ t := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
      · simp [M, (hdiff i₀).mpr rfl, cepKilledTail_def]
      · intro a _ ha
        have hMa : M z a = 0 := by simp [M, hdiff a, ha]
        rw [hMa, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hres]
    simp only [cepMaxKilledTail, i₀.pos, ↓reduceDIte]
    exact Finset.le_sup' (fun i : Fin n ↦ cepKilledTail n c r i t) (Finset.mem_univ i₀)
  have hEC := hasEntropicContraction_of_hasGeometricContraction hPt hPt_stat hπ_probH hπ_posH hSec
    hGC μH hμH
  rw [sub_sub_cancel] at hEC
  have hInt_eq : LH * detKernel (R := ℝ) (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) =
      detKernel (R := ℝ) (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) * L := by
    ext x y
    simp only [Matrix.mul_apply, detKernel_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (Hamming.toHamming y)]
    · simp only [Hamming.ofHamming_toHamming, ↓reduceIte]; rfl
    · intro z _ hz
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [← h]; rfl) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPt_eq : ∀ x y : Hamming (fun _ : Fin n ↦ S),
      Pt x y = NormedSpace.exp (t • L) (Hamming.ofHamming x) (Hamming.ofHamming y) := by
    intro x y
    have hfib := sum_exp_smul_fiber_eq (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) hInt_eq
      x (Hamming.ofHamming y) t
    rw [Finset.sum_eq_single y] at hfib
    · simpa [Pt] using hfib
    · intro z _ hz
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Hamming.ofHamming.injective h) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  have hvec_eq : ∀ y : Hamming (fun _ : Fin n ↦ S),
      (μH ᵥ* Pt) y = (μ ᵥ* NormedSpace.exp (t • L)) (Hamming.ofHamming y) := fun y ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Fintype.sum_equiv (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) _ _ fun x ↦ by
      rw [hPt_eq x y]
  have hrel_lhs : relEntropy (μH ᵥ* Pt) πH = relEntropy (μ ᵥ* NormedSpace.exp (t • L)) π := by
    simp only [relEntropy_def]
    exact Fintype.sum_equiv (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) _ _ fun y ↦ by
      rw [hvec_eq y]
  have hrel_rhs : relEntropy μH πH = relEntropy μ π := by
    simp only [relEntropy_def]
    exact Fintype.sum_equiv (Hamming.ofHamming (β := fun _ : Fin n ↦ S)) _ _ fun _ ↦ rfl
  rwa [hrel_lhs, hrel_rhs] at hEC

end ColoredExclusion

end Papers.arxiv_2401_17148
