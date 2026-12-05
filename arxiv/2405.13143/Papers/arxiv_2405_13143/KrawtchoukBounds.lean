module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Bounds on Binary Krawtchouk Polynomials

This module formalizes Section 6 and the introductory Krawtchouk bounds of `arXiv:2405.13143`:

- **Real-rooted polynomials and elementary symmetric bounds** (`fact:truncation`, `lemma:tao`,
  `lemma:elem-sym-ineq`, `cor:bijlsv-ineq`), including an explicit counterexample to the literal
  "only if" equality clause of `lemma:elem-sym-ineq` (`elemSymIneq_onlyIf_counterexample`).
- **Entropy-based Krawtchouk upper bounds** (`prop:Harm-bound-H`, `cor:Harm-bound`) proved via
  discrete Fourier inversion over `(n + 1)`-th roots of unity and the binary entropy bound
  `H(1/2 + γ) ≥ 1 - 4 γ^2`.
- **Krasikov ratio bound and Krawtchouk lower bounds** (`krasikov_ratio_le`,
  `krasikov_ratio_lt`, `claim:K-lb`, `claim:sK-lb`), together with explicit counterexamples to the
  unguarded statements when `2 ℓ > n`, `2 i > n`, or `ℓ = 0`.
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Polynomial Cslib Cslib.BitString
open scoped BigOperators

/-! ### Part 1: Real-rooted polynomials, truncation, Tao's lemma, and `cor:bijlsv-ineq` -/

/-- A sequence `s : ℕ → ℝ` is `n`-attainable if `s 0 = 1` and its normalized elementary symmetric
polynomial `∑_{k=0}^n (-1)^k C(n, k) s_k X^(n - k)` factors completely into linear factors over
`ℝ`, i.e., `C(n, k) s_k = e_k(y)` for some real tuple `y : Fin n → ℝ`. -/
@[expose] def IsAttainable (n : ℕ) (s : ℕ → ℝ) : Prop :=
  s 0 = 1 ∧ ∃ y : Fin n → ℝ, ∀ k ≤ n, (n.choose k : ℝ) * s k =
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i

/-- Vieta's formula: the `(n - k)`-th coefficient of `∏ i : Fin n, (X - C (y i))` is
`(-1)^k * ∑_{|S| = k} ∏_{i ∈ S} y_i`. -/
private theorem coeff_prod_X_sub_C {n : ℕ} (y : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (∏ i : Fin n, (X - C (y i))).coeff (n - k) =
      (-1 : ℝ) ^ k * ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i := by
  classical
  have hprod : (∏ i : Fin n, (X - C (y i))) =
      ∑ S : Finset (Fin n), C ((-1 : ℝ) ^ #S * ∏ i ∈ S, y i) * X ^ (n - #S) := by
    have h1 : (∏ i : Fin n, (X - C (y i))) = ∏ i : Fin n, (C (-y i) + X) :=
      prod_congr rfl fun i _ => by rw [map_neg]; ring
    rw [h1, prod_add]
    refine sum_congr rfl fun S _ => ?_
    have h2 : (∏ i ∈ S, C (-y i)) = C ((-1 : ℝ) ^ #S * ∏ i ∈ S, y i) := by
      rw [← map_prod, prod_neg]
    have h3 : (∏ _i ∈ univ \ S, (X : ℝ[X])) = X ^ (n - #S) := by
      rw [prod_const, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    rw [h2, h3]
  rw [hprod, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [← sum_filter, mul_sum]
  have hfilt : (univ.filter fun S : Finset (Fin n) => n - k = n - #S) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have hSn : #S ≤ n := by simpa using card_le_univ S
    omega
  rw [hfilt]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_powersetCard.1 hS).2]

/-- The polynomial `∏ i : Fin n, (X - C (y i))` expands as
`∑ k ∈ range (n + 1), C ((-1)^k * e_k(y)) * X^(n - k)`. -/
private theorem prod_X_sub_C_eq_sum {n : ℕ} (y : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (y i))) =
      ∑ k ∈ range (n + 1),
        C ((-1 : ℝ) ^ k * ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i) *
          X ^ (n - k) := by
  ext m
  have hdeg : (∏ i : Fin n, (X - C (y i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i))]
    simp
  by_cases hm : m ≤ n
  · rw [show m = n - (n - m) by omega, coeff_prod_X_sub_C y (by omega), finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [sum_eq_single (n - m)]
    · simp
    · intro k hk hne
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp [show n - (n - m) ≠ n - k by omega]
    · intro hmem
      exact absurd (mem_range.2 (by omega)) hmem
  · have hlt : n < m := not_le.1 hm
    rw [coeff_eq_zero_of_natDegree_lt (by omega), finsetSum_coeff]
    symm
    refine sum_eq_zero fun k _ => ?_
    rw [coeff_C_mul_X_pow]
    simp only [show m ≠ n - k by omega, ↓reduceIte]

/-- A monic polynomial `P : ℝ[X]` splits over `ℝ` iff `P.roots.card = P.natDegree`. Here we prove
directly via Rolle's theorem that if `P = ∏ i : Fin (m + 1), (X - C (y i))`, then
`(m + 1)⁻¹ • Polynomial.derivative P` also factors as `∏ i : Fin m, (X - C (z i))`. -/
private theorem pow_sub_one_dvd_derivative {P : ℝ[X]} {r : ℝ} {k : ℕ}
    (hdvd : (X - C r) ^ k ∣ P) : (X - C r) ^ (k - 1) ∣ Polynomial.derivative P := by
  rcases k with _ | k
  · simp
  · rcases hdvd with ⟨Q, rfl⟩
    rw [Nat.add_sub_cancel, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
    refine dvd_add ?_ ?_
    · exact ⟨C ((k + 1 : ℕ) : ℝ) * Q, by rw [Nat.add_sub_cancel]; ring⟩
    · exact ⟨(X - C r) * Polynomial.derivative Q, by rw [pow_succ]; ring⟩

private theorem derivative_splits_of_prod_X_sub_C {m : ℕ} (y : Fin (m + 1) → ℝ) :
    ∃ z : Fin m → ℝ,
      C (((m + 1 : ℕ) : ℝ)⁻¹) * Polynomial.derivative (∏ i : Fin (m + 1), (X - C (y i))) =
        ∏ i : Fin m, (X - C (z i)) := by
  classical
  set P : ℝ[X] := ∏ i : Fin (m + 1), (X - C (y i))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i))
  have hP_deg : P.natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i))]
    simp
  have hP_roots_card : P.roots.card = m + 1 := by
    have hroots : P.roots = (univ : Finset (Fin (m + 1))).val.map y := by
      have hne : (∏ i : Fin (m + 1), (X - C (y i))) ≠ 0 := hP_monic.ne_zero
      rw [roots_prod _ _ hne]
      simp [roots_X_sub_C]
    simp [hroots]
  set Q : ℝ[X] := C (((m + 1 : ℕ) : ℝ)⁻¹) * Polynomial.derivative P
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hQ_monic : Q.Monic := by
    have hlead : (Polynomial.derivative P).leadingCoeff = ((m + 1 : ℕ) : ℝ) := by
      have h1 := coeff_derivative P m
      rw [← hP_deg] at h1
      have hdeg' : (Polynomial.derivative P).natDegree = m := by
        rw [natDegree_derivative, hP_deg]
        exact Nat.add_sub_cancel m 1
      have hlc : (Polynomial.derivative P).leadingCoeff = (Polynomial.derivative P).coeff m := by
        rw [leadingCoeff, hdeg']
      rw [hlc, h1, ← leadingCoeff, hP_monic.leadingCoeff, one_mul]
      push_cast; rfl
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hm1), coeff_C_mul,
      ← leadingCoeff, hlead, inv_mul_cancel₀ hm1]
  have hQ_deg : Q.natDegree = m := by
    have hpos : (Polynomial.derivative P).coeff m ≠ 0 := by
      rw [coeff_derivative, ← hP_deg, ← leadingCoeff, hP_monic.leadingCoeff, one_mul]
      exact_mod_cast hm1
    have hdeg' : (Polynomial.derivative P).natDegree = m :=
      le_antisymm (by have := natDegree_derivative_le P; omega) (le_natDegree_of_ne_zero hpos)
    rw [natDegree_C_mul (inv_ne_zero hm1), hdeg']
  -- Show `Q.roots.card = m` by counting repeated roots + Rolle roots
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hdP_ne : Polynomial.derivative P ≠ 0 := fun h => hQ_ne (by simp [Q, h])
  have hQ_roots : Q.roots = (Polynomial.derivative P).roots := roots_C_mul _ (inv_ne_zero hm1)
  have hQ_roots_card : Q.roots.card = m := by
    refine le_antisymm (by rw [← hQ_deg]; exact card_roots' Q) ?_
    rw [hQ_roots]
    set S : Finset ℝ := P.roots.toFinset
    have hS_ne : S.Nonempty := by
      have : 0 < P.roots.card := by omega
      exact Multiset.toFinset_nonempty.2 (Multiset.card_pos.1 this)
    set k := S.card
    have hk_pos : 1 ≤ k := card_pos.2 hS_ne
    let emb : Fin k ↪o ℝ := S.orderEmbOfFin rfl
    -- For each `j < k - 1`, Rolle's theorem gives a root `b j ∈ (emb j, emb (j+1))` of `derivative
    -- P`
    have hrolle : ∀ j : Fin (k - 1),
        ∃ b : ℝ, emb ⟨j.1, by omega⟩ < b ∧ b < emb ⟨j.1 + 1, by omega⟩ ∧
          (Polynomial.derivative P).eval b = 0 := by
      intro j
      set a₁ := emb ⟨j.1, by omega⟩
      set a₂ := emb ⟨j.1 + 1, by omega⟩
      have ha_lt : a₁ < a₂ := emb.strictMono (by simp [Fin.lt_def])
      have ha1_mem : a₁ ∈ P.roots := Multiset.mem_toFinset.1 (orderEmbOfFin_mem S rfl _)
      have ha2_mem : a₂ ∈ P.roots := Multiset.mem_toFinset.1 (orderEmbOfFin_mem S rfl _)
      have heval1 : P.eval a₁ = 0 := (mem_roots hP_monic.ne_zero).1 ha1_mem
      have heval2 : P.eval a₂ = 0 := (mem_roots hP_monic.ne_zero).1 ha2_mem
      obtain ⟨b, hb_mem, hb_deriv⟩ :=
        exists_deriv_eq_zero ha_lt P.continuousOn (heval1.trans heval2.symm)
      refine ⟨b, hb_mem.1, hb_mem.2, ?_⟩
      rw [(P.hasDerivAt b).deriv] at hb_deriv
      exact hb_deriv
    choose b hb_gt hb_lt hb_root using hrolle
    have hb_inj : Function.Injective b := by
      intro j₁ j₂ hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : emb ⟨j₁.1 + 1, by omega⟩ ≤ emb ⟨j₂.1, by omega⟩ :=
          emb.monotone (by simp [Fin.le_def]; omega)
        linarith [hb_lt j₁, hb_gt j₂]
      · have hle : emb ⟨j₂.1 + 1, by omega⟩ ≤ emb ⟨j₁.1, by omega⟩ :=
          emb.monotone (by simp [Fin.le_def]; omega)
        linarith [hb_lt j₂, hb_gt j₁]
    set B : Finset ℝ := univ.image b
    have hB_card : B.card = k - 1 := by
      rw [card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin]
    have hdisj : Disjoint S B := by
      rw [disjoint_left]
      intro r hrS hrB
      obtain ⟨j, _, rfl⟩ := mem_image.1 hrB
      obtain ⟨idx, hidx⟩ : ∃ idx : Fin k, emb idx = b j := by
        have hmem : b j ∈ Set.range emb := by
          simpa [emb, range_orderEmbOfFin] using hrS
        exact hmem
      have h1 : (⟨j.1, by omega⟩ : Fin k) < idx := emb.lt_iff_lt.1 (hidx ▸ hb_gt j)
      have h2 : idx < (⟨j.1 + 1, by omega⟩ : Fin k) := emb.lt_iff_lt.1 (hidx.symm ▸ hb_lt j)
      simp only [Fin.lt_def] at h1 h2
      omega
    have hsum_mult : ∑ r ∈ S ∪ B, (Polynomial.derivative P).rootMultiplicity r ≤
        (Polynomial.derivative P).roots.card := by
      have hcard : (Polynomial.derivative P).roots.card =
          ∑ r ∈ (Polynomial.derivative P).roots.toFinset,
            (Polynomial.derivative P).roots.count r :=
        (Multiset.toFinset_sum_count_eq _).symm
      rw [hcard]
      have hsub : (S ∪ B).filter (fun r => 0 < (Polynomial.derivative P).rootMultiplicity r) ⊆
          (Polynomial.derivative P).roots.toFinset := by
        intro r hr
        rw [Multiset.mem_toFinset, mem_roots hdP_ne]
        exact (rootMultiplicity_pos hdP_ne).1 (mem_filter.1 hr).2
      calc ∑ r ∈ S ∪ B, (Polynomial.derivative P).rootMultiplicity r
          = ∑ r ∈ (S ∪ B).filter (fun r => 0 < (Polynomial.derivative P).rootMultiplicity r),
              (Polynomial.derivative P).rootMultiplicity r := by
            rw [sum_filter]
            refine sum_congr rfl fun r _ => ?_
            by_cases h0 : 0 < (Polynomial.derivative P).rootMultiplicity r
            · simp [h0]
            · simp [Nat.eq_zero_of_not_pos h0]
        _ ≤ ∑ r ∈ (Polynomial.derivative P).roots.toFinset,
              (Polynomial.derivative P).roots.count r := by
            refine sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _) |>.trans_eq' ?_
            refine sum_congr rfl fun r _ => count_roots (Polynomial.derivative P)
    have hS_bound : ∑ r ∈ S, (P.rootMultiplicity r - 1) ≤
        ∑ r ∈ S, (Polynomial.derivative P).rootMultiplicity r := by
      refine sum_le_sum fun r _ => ?_
      exact (le_rootMultiplicity_iff hdP_ne).2
        (pow_sub_one_dvd_derivative (pow_rootMultiplicity_dvd P r))
    have hS_sum : ∑ r ∈ S, (P.rootMultiplicity r - 1) = m + 1 - k := by
      have hpos : ∀ r ∈ S, 1 ≤ P.rootMultiplicity r := fun r hr =>
        Nat.succ_le_of_lt ((rootMultiplicity_pos hP_monic.ne_zero).2
          ((mem_roots hP_monic.ne_zero).1 (Multiset.mem_toFinset.1 hr)))
      have hadd : (∑ r ∈ S, (P.rootMultiplicity r - 1)) + k = ∑ r ∈ S, P.rootMultiplicity r := by
        have h1 : k = ∑ _r ∈ S, 1 := by simp [k]
        rw [h1, ← sum_add_distrib]
        exact sum_congr rfl fun r hr => Nat.sub_add_cancel (hpos r hr)
      have htot : ∑ r ∈ S, P.rootMultiplicity r = m + 1 := by
        rw [← hP_roots_card, ← Multiset.toFinset_sum_count_eq]
        exact sum_congr rfl fun r _ => (count_roots P).symm
      omega
    have hB_bound : k - 1 ≤ ∑ r ∈ B, (Polynomial.derivative P).rootMultiplicity r := by
      rw [← hB_card, card_eq_sum_ones]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨j, _, rfl⟩ := mem_image.1 hr
      exact Nat.succ_le_of_lt ((rootMultiplicity_pos hdP_ne).2 (hb_root j))
    rw [sum_union hdisj] at hsum_mult
    omega
  -- Now `Q` is monic with `Q.roots.card = Q.natDegree = m`, so it equals `∏ r ∈ Q.roots, (X - C r)`
  have hQ_prod : (Q.roots.map fun a => X - C a).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ_monic (hQ_roots_card.trans hQ_deg.symm)
  let e : Fin m ≃ Fin Q.roots.toList.length :=
    finCongr (by rw [Multiset.length_toList, hQ_roots_card])
  refine ⟨fun i => Q.roots.toList.get (e i), ?_⟩
  conv_lhs =>
    rw [← hQ_prod, (Multiset.coe_toList Q.roots).symm, Multiset.map_coe, Multiset.prod_coe]
  rw [← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get Q.roots.toList, List.map_ofFn]
  refine List.ext_getElem (by simp [hQ_roots_card]) fun j h₁ h₂ => ?_
  simp [e]

/-- **Fact (`fact:truncation`)**: if `(s_0, ..., s_n)` is attainable, then `(s_0, ..., s_ℓ)` is
attainable for every `1 ≤ ℓ ≤ n`. -/
theorem IsAttainable.truncate {n ℓ : ℕ} {s : ℕ → ℝ} (hs : IsAttainable n s) (hℓ : ℓ ≤ n) :
    IsAttainable ℓ s := by
  have hstep : ∀ m : ℕ, IsAttainable (m + 1) s → IsAttainable m s := by
    intro m ⟨hs0, y, hy⟩
    refine ⟨hs0, ?_⟩
    obtain ⟨z, hz⟩ := derivative_splits_of_prod_X_sub_C y
    refine ⟨z, fun k hk => ?_⟩
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (m - k)) hz
    rw [coeff_prod_X_sub_C z hk, coeff_C_mul, coeff_derivative,
      show m - k + 1 = m + 1 - k by omega, coeff_prod_X_sub_C y (by omega),
      ← hy k (by omega)] at hcoeff
    have hchoose : ((m + 1 - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
      have hnat : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
        have h1 := Nat.choose_mul_succ_eq m k
        linarith
      exact_mod_cast hnat
    have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hEq : (-1 : ℝ) ^ k * ((m.choose k : ℝ) * s k) =
        (-1 : ℝ) ^ k * ∑ S ∈ (univ : Finset (Fin m)).powersetCard k, ∏ i ∈ S, z i := by
      rw [← hcoeff]
      have hcast : ((m - k : ℕ) : ℝ) + 1 = ((m + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (show m - k + 1 = m + 1 - k by omega)
      rw [hcast]
      have : ((m + 1 : ℕ) : ℝ)⁻¹ * ((-1 : ℝ) ^ k * (((m + 1).choose k : ℝ) * s k) *
          ((m + 1 - k : ℕ) : ℝ)) =
          (-1 : ℝ) ^ k * ((((m + 1 - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ)) /
            ((m + 1 : ℕ) : ℝ) * s k) := by ring
      rw [this, hchoose, mul_div_cancel_left₀ _ hm1]
    exact mul_left_cancel₀ hsign hEq
  obtain ⟨d, rfl⟩ : ∃ d, n = ℓ + d := ⟨n - ℓ, by omega⟩
  clear hℓ
  induction d with
  | zero => simpa using hs
  | succ d ih => exact ih (hstep (ℓ + d) (by simpa [Nat.add_assoc] using hs))

/-- Newton's quadratic identity: `(∑ y_i)^2 = ∑ y_i^2 + 2 ∑_{|S| = 2} ∏_{i ∈ S} y_i`. -/
private theorem sq_sum_eq_sum_sq_add_two_mul_e2 {n : ℕ} (y : Fin n → ℝ) :
    (∑ i : Fin n, y i) ^ 2 =
      (∑ i : Fin n, y i ^ 2) +
        2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ S, y i := by
  classical
  have h1 : (∑ i : Fin n, y i) ^ 2 = ∑ p : Fin n × Fin n, y p.1 * y p.2 := by
    rw [sq, sum_mul_sum, Fintype.sum_prod_type]
  rw [h1, ← sum_filter_add_sum_filter_not (univ : Finset (Fin n × Fin n)) (fun p => p.1 = p.2)]
  congr 1
  · refine sum_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by rw [← (mem_filter.1 hp₁).2, ← (mem_filter.1 hp₂).2,
        h]))
      (fun i _ => ⟨(i, i), mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)
      (fun p hp => by rw [(mem_filter.1 hp).2, sq])
  · rw [← sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
      (t := (univ : Finset (Fin n)).powersetCard 2) (fun p hp => by
        rw [mem_powersetCard]
        exact ⟨subset_univ _, card_pair (mem_filter.1 hp).2⟩)]
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
    have hfilt : ((univ.filter fun p : Fin n × Fin n => ¬p.1 = p.2).filter
        fun p => ({p.1, p.2} : Finset (Fin n)) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hij, hset⟩
        have hi : i ∈ ({a, b} : Finset (Fin n)) := hset ▸ mem_insert_self i {j}
        have hj : j ∈ ({a, b} : Finset (Fin n)) := hset ▸ mem_insert_of_mem (mem_singleton_self j)
        simp only [mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> tauto
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · subst h1; subst h2; exact ⟨hab, rfl⟩
        · subst h1; subst h2; exact ⟨hab.symm, pair_comm _ _⟩
    rw [hfilt, sum_pair (by simp [hab]), prod_pair hab]
    ring

/-- **Lemma (`lemma:tao`)**: for any `n`-attainable sequence `s` and `1 ≤ ℓ ≤ n`,
`|s ℓ|^(2/ℓ) ≤ (ℓ - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2`. -/
theorem IsAttainable.abs_rpow_le {n ℓ : ℕ} {s : ℕ → ℝ} (hs : IsAttainable n s)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    |s ℓ| ^ ((2 : ℝ) / (ℓ : ℝ)) ≤ ((ℓ : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2 := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  by_cases h1 : ℓ = 1
  · subst h1
    simp [sq_abs]
  · have hℓ2 : 2 ≤ ℓ := by omega
    obtain ⟨_, y, hy⟩ := hs.truncate hℓn
    have hsn : s ℓ = ∏ i : Fin ℓ, y i := by
      have h := hy ℓ le_rfl
      have hpc : (univ : Finset (Fin ℓ)).powersetCard ℓ = {univ} := by
        simpa using powersetCard_self (univ : Finset (Fin ℓ))
      rw [Nat.choose_self, Nat.cast_one, one_mul, hpc] at h
      simpa using h
    have hs1 : (ℓ : ℝ) * s 1 = ∑ i : Fin ℓ, y i := by
      have h := hy 1 hℓ1
      rw [Nat.choose_one_right, powersetCard_one, sum_map] at h
      simpa using h
    have hs2 : ((ℓ.choose 2 : ℕ) : ℝ) * s 2 =
        ∑ S ∈ (univ : Finset (Fin ℓ)).powersetCard 2, ∏ i ∈ S, y i := hy 2 hℓ2
    have hchoose2 : 2 * ((ℓ.choose 2 : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      have hnat : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
      have hcast : (2 * ℓ.choose 2 : ℕ) = ℓ * (ℓ - 1) := hnat
      have hreal : (2 : ℝ) * (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcast
      rw [Nat.cast_sub hℓ1, Nat.cast_one] at hreal
      exact hreal
    have hsum_sq : ∑ i : Fin ℓ, y i ^ 2 =
        (ℓ : ℝ) * (((ℓ : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2) := by
      have hnewt := sq_sum_eq_sum_sq_add_two_mul_e2 y
      rw [← hs1, ← hs2, ← mul_assoc, hchoose2] at hnewt
      linarith
    have hamgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin ℓ))
      (fun _ => (ℓ : ℝ)⁻¹) (fun i => y i ^ 2)
      (fun _ _ => inv_nonneg.2 hℓpos.le)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hℓpos.ne'])
      (fun _ _ => sq_nonneg _)
    have hlhs : ∏ i : Fin ℓ, (y i ^ 2) ^ (ℓ : ℝ)⁻¹ = |s ℓ| ^ ((2 : ℝ) / (ℓ : ℝ)) := by
      rw [Real.finsetProd_rpow _ _ (fun i _ => sq_nonneg (y i)),
        prod_pow, ← hsn, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
    rw [hlhs, ← mul_sum, hsum_sq, inv_mul_cancel_left₀ hℓpos.ne'] at hamgm
    exact hamgm

/-- **Lemma (`lemma:elem-sym-ineq`, inequality)**: for every `y : Fin n → ℝ` and `1 ≤ ℓ ≤ n`,
`|∑_{|S| = ℓ} ∏_{i ∈ S} y_i| ≤ C(n, ℓ) * ( ((ℓ-1)/(n-1)) (∑ y_i^2 / n) +
  (1 - (ℓ-1)/(n-1)) ((∑ y_i)^2 / n^2) )^(ℓ/2)`. -/
theorem abs_elemSym_le {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (y : Fin n → ℝ) :
    |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ i ∈ S, y i| ≤
      (n.choose ℓ : ℝ) *
        ((((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / n) +
          (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
            ((ℓ : ℝ) / 2) := by
  have hn1 : 1 ≤ n := hℓ1.trans hℓn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  by_cases h1 : ℓ = 1
  · subst h1
    rw [Nat.choose_one_right, powersetCard_one, sum_map]
    simp only [Function.Embedding.coeFn_mk, prod_singleton, Nat.cast_one, sub_self, zero_div,
      zero_mul, sub_zero, one_mul, zero_add]
    have hsq : ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) =
        |∑ i : Fin n, y i| / n := by
      rw [← div_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn_pos]
    rw [hsq, mul_div_cancel₀ _ hn_pos.ne']
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hn2 : 2 ≤ n := hℓ2.trans hℓn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2
      linarith
    set s : ℕ → ℝ := fun k =>
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i) / (n.choose k : ℝ)
    have hs : IsAttainable n s := by
      refine ⟨by simp [s], y, fun k hk => ?_⟩
      have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
      simp [s, mul_div_cancel₀ _ hc]
    have htao := hs.abs_rpow_le hℓ1 hℓn
    -- Rewrite RHS of `htao` into the lemma's convex combination
    have hS1 : s 1 = (∑ i : Fin n, y i) / n := by
      simp [s, powersetCard_one, sum_map]
    have hS2 : 2 * ((n.choose 2 : ℕ) : ℝ) * s 2 =
        (∑ i : Fin n, y i) ^ 2 - ∑ i : Fin n, y i ^ 2 := by
      have hc2 : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn2).ne'
      have hnewt := sq_sum_eq_sum_sq_add_two_mul_e2 y
      have : ((n.choose 2 : ℕ) : ℝ) * s 2 =
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ S, y i := by
        simp [s, mul_div_cancel₀ _ hc2]
      linarith
    have hchoose2 : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hn1, Nat.cast_one] at hreal
      exact hreal
    have hs2_eq : s 2 =
      ((∑ i : Fin n, y i) ^ 2 - ∑ i : Fin n, y i ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [eq_div_iff (mul_pos hn_pos hn1_pos).ne', mul_comm, ← hchoose2, hS2]
    have hrhs_eq : ((ℓ : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2 =
        (((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / n) +
          (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2) := by
      rw [hS1, hs2_eq]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    rw [hrhs_eq] at htao
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) htao
      (div_nonneg hℓ_pos.le zero_le_two)
    rw [← Real.rpow_mul (abs_nonneg _),
      show (2 : ℝ) / (ℓ : ℝ) * ((ℓ : ℝ) / 2) = 1 by field_simp [hℓ_pos.ne'],
      Real.rpow_one] at hpow
    have hchoose_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓn)
    have habs_s : |s ℓ| =
        |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ i ∈ S, y i| / (n.choose ℓ : ℝ) := by
      simp [s, abs_div, abs_of_pos hchoose_pos]
    rw [habs_s, div_le_iff₀ hchoose_pos] at hpow
    exact hpow.trans_eq (mul_comm _ _)

/-- **Lemma (`lemma:elem-sym-ineq`, "if" equality clause)**: equality holds whenever `y` is constant
or `ℓ = 1`. -/
theorem abs_elemSym_eq_of_const_or_one {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (y : Fin n → ℝ)
    (h : (∃ c : ℝ, ∀ i, y i = c) ∨ ℓ = 1) :
    |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ i ∈ S, y i| =
      (n.choose ℓ : ℝ) *
        ((((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / n) +
          (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
            ((ℓ : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hℓ1.trans hℓn)
  rcases h with ⟨c, hc⟩ | rfl
  · simp_rw [hc]
    have hlhs : |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ _i ∈ S, c| =
        (n.choose ℓ : ℝ) * |c| ^ ℓ := by
      rw [sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.1 hS).2],
        sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hsum1 : (∑ _i : Fin n, c) ^ 2 / (n : ℝ) ^ 2 = c ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_div_cancel_left₀]
      positivity
    have hsum2 : (∑ _i : Fin n, c ^ 2) / n = c ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [hlhs, hsum1, hsum2,
      show (((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * c ^ 2 + (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * c ^ 2 =
        c ^ 2 by ring,
      ← sq_abs c, show |c| ^ 2 = |c| ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_mul (abs_nonneg c),
      show ((2 : ℕ) : ℝ) * ((ℓ : ℝ) / 2) = (ℓ : ℝ) by norm_num; ring, Real.rpow_natCast]
  · rw [Nat.choose_one_right, powersetCard_one, sum_map]
    simp only [Function.Embedding.coeFn_mk, prod_singleton, Nat.cast_one, sub_self, zero_div,
      zero_mul, sub_zero, one_mul, zero_add]
    have hsq : ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) =
        |∑ i : Fin n, y i| / n := by
      rw [← div_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn_pos]
    rw [hsq, mul_div_cancel₀ _ hn_pos.ne']

/-- **Counterexample to the literal "only if" equality clause of `lemma:elem-sym-ineq`**:
at `n = 2, ℓ = 2, y = ![1, -1]`, equality holds even though `y` is non-constant and `ℓ ≠ 1`. -/
theorem elemSymIneq_onlyIf_counterexample :
    ∃ (n ℓ : ℕ) (y : Fin n → ℝ), 1 ≤ ℓ ∧ ℓ ≤ n ∧ ℓ ≠ 1 ∧ ¬(∀ i j, y i = y j) ∧
      |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ i ∈ S, y i| =
        (n.choose ℓ : ℝ) *
          ((((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / n) +
            (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
              ((ℓ : ℝ) / 2) := by
  refine ⟨2, 2, ![1, -1], by omega, le_rfl, by omega, ?_, ?_⟩
  · intro h
    have h01 := h 0 1
    norm_num at h01
  · have hpow : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin 2))
    rw [hpow, sum_singleton, Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

/-- **Corollary (`cor:bijlsv-ineq`)**: for all `1 ≤ ℓ ≤ n` and `w ≤ n` (with signed sum
`t = n - 2w`), `|N\sK_n(ℓ, t)| ≤ (ℓ / n + t^2 / n^2)^(ℓ / 2)`. -/
theorem abs_normKrawtchouk_le {n ℓ w : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hw : w ≤ n) :
    |normKrawtchouk n ℓ w| ≤
      ((ℓ : ℝ) / n + ((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ : ℝ) / 2) := by
  obtain ⟨x, hx⟩ := weightLayer_nonempty hw
  have hwx : weight x = w := mem_weightLayer.1 hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hℓ1.trans hℓn)
  have hchoose_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓn)
  let y : Fin n → ℝ := fun i => signVal (x i)
  have helem := abs_elemSym_le hℓ1 hℓn y
  have hsum_prod : ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∏ i ∈ S, y i =
      Real.krawtchoukEval 2 n ℓ w := by
    rw [← hwx, ← sum_powersetCard_chi_eq_krawtchoukEval]
    exact sum_congr rfl fun S _ => (chi_eq_prod_signVal S x).symm
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) - 2 * w := by
    simpa [y, signSum_eq_sum, hwx] using signSum_fin x
  have hsum_sq : ∑ i : Fin n, y i ^ 2 = n := by
    have hsq (i : Fin n) : y i ^ 2 = 1 := by
      simp [y, sq, signVal_mul_self]
    simp [hsq]
  rw [hsum_prod, hsum_y, hsum_sq, div_self hn_pos.ne'] at helem
  have hfrac_le : ((ℓ : ℝ) - 1) / ((n : ℝ) - 1) ≤ (ℓ : ℝ) / n := by
    by_cases hn1 : n = 1
    · subst hn1
      have : ℓ = 1 := by omega
      subst this
      norm_num
    · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have hn2 : 2 ≤ n := by omega
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      rw [div_le_div_iff₀ hn1_pos hn_pos]
      have hℓn' : (ℓ : ℝ) ≤ n := Nat.cast_le.2 hℓn
      nlinarith
  have hfrac_nn : 0 ≤ ((ℓ : ℝ) - 1) / ((n : ℝ) - 1) := by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      exact div_nonneg (by have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ1; linarith)
        (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn2; linarith)
  have hbase_le :
      (((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * 1 +
        (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * (((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2) ≤
      (ℓ : ℝ) / n + ((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2 := by
    nlinarith [div_nonneg (sq_nonneg ((n : ℝ) - 2 * w)) (sq_nonneg (n : ℝ))]
  have hbase_nn : 0 ≤ (((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * 1 +
      (1 - ((ℓ : ℝ) - 1) / ((n : ℝ) - 1)) * (((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2) := by
    have hle1 : ((ℓ : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 :=
      hfrac_le.trans ((div_le_one hn_pos).2 (Nat.cast_le.2 hℓn))
    nlinarith [div_nonneg (sq_nonneg ((n : ℝ) - 2 * w)) (sq_nonneg (n : ℝ))]
  rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hchoose_pos, div_le_iff₀ hchoose_pos, mul_comm]
  exact helem.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hbase_nn hbase_le (by positivity)) hchoose_pos.le)

/-! ### Part 2: Entropy upper bounds (`prop:Harm-bound-H` and `cor:Harm-bound`) -/

/-- Binary entropy in bits `H(p) = Real.qaryEntropyReal 2 p` satisfies `H(1 - p) = H(p)`. -/
theorem binEntropy2_one_sub (p : ℝ) :
    Real.qaryEntropyReal 2 (1 - p) = Real.qaryEntropyReal 2 p := by
  rw [Real.qaryEntropyReal_def, Real.qaryEntropyReal_def,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, mul_zero, zero_add, zero_add,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]

/-- At `p = 1`, `Real.qaryEntropyReal 2 1 = 0`. -/
theorem binEntropy2_one : Real.qaryEntropyReal 2 1 = 0 := by
  rw [← sub_zero (1 : ℝ), binEntropy2_one_sub, Real.qaryEntropyReal_zero]

/-- Elementary binomial upper bound `C(n, k) ≤ 2^(n * H(k / n))` for `k ≤ n` (`n ≥ 1`). -/
theorem choose_le_two_rpow_mul_binEntropy2 {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((k : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k = n
  · subst hkn
    rw [Nat.choose_self, div_self hn_pos.ne', binEntropy2_one, mul_zero, Real.rpow_zero]
    simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have hnk_pos : (0 : ℝ) < n - k := by
    have : k < n := lt_of_le_of_ne hk hkn
    have : (k : ℝ) < n := Nat.cast_lt.2 this
    linarith
  set p : ℝ := (k : ℝ) / n
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hp1 : 0 < 1 - p := by
    have : 1 - p = ((n : ℝ) - k) / n := by simp [p]; field_simp [hn_pos.ne']
    rw [this]
    exact div_pos hnk_pos hn_pos
  have hbinom : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    have hsum := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hsum
    have hmem : k ∈ range (n + 1) := mem_range.2 (Nat.lt_succ_of_le hk)
    have hle := single_le_sum (f := fun m => p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ))
      (fun m _ => by positivity) hmem
    linarith [hsum]
  have hpow_eq : (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 p) =
    (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
    rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
      zero_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [Real.rpow_def_of_pos two_pos]
    have hexp : Real.log 2 * ((n : ℝ) * ((-p * Real.log p + -(1 - p) * Real.log (1 - p)) /
        Real.log 2)) = -((k : ℝ) * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
        rw [Nat.cast_sub hk]
        simp [p]
        field_simp [hn_pos.ne']
      have hk' : (k : ℝ) = (n : ℝ) * p := by simp [p, mul_div_cancel₀ _ hn_pos.ne']
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      rw [hnk, hk']
      field_simp [hlog2]
      ring
    rw [hexp, Real.exp_neg, Real.exp_add, mul_comm (k : ℝ), mul_comm ((n - k : ℕ) : ℝ),
      ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos hp1, Real.rpow_natCast, Real.rpow_natCast]
  rw [hpow_eq, ← one_div, le_div_iff₀ (by positivity)]
  linarith

/-- Polynomial generating identity for binary Krawtchouk evaluations over `ℂ`:
`(1 + z)^(n - w) * (1 - z)^w = ∑ j ∈ range (n + 1), K_n(j, w) * z^j` for `w ≤ n`. -/
private theorem complex_krawtchouk_generating {n w : ℕ} (hw : w ≤ n) (z : ℂ) :
    (1 + z) ^ (n - w) * (1 - z) ^ w =
      ∑ j ∈ range (n + 1), (Real.krawtchoukEval 2 n j w : ℂ) * z ^ j := by
  let P : Polynomial ℤ := (1 + (2 - 1 : Polynomial ℤ) * X) ^ (n - w) * (1 - X) ^ w
  have hP_deg : P.natDegree ≤ n := by
    have h1 : ((1 + (2 - 1 : Polynomial ℤ) * X) ^ (n - w)).natDegree ≤ n - w := by
      refine (natDegree_pow_le).trans ?_
      have : (1 + (2 - 1 : Polynomial ℤ) * X).natDegree ≤ 1 := by
        have heq : (1 + (2 - 1 : Polynomial ℤ) * X) = X + 1 := by ring
        rw [heq]; simp
      exact Nat.mul_le_mul_left _ this |>.trans (by simp)
    have h2 : ((1 - X : Polynomial ℤ) ^ w).natDegree ≤ w := by
      refine (natDegree_pow_le).trans ?_
      have : (1 - X : Polynomial ℤ).natDegree ≤ 1 := by
        calc (1 - X : Polynomial ℤ).natDegree
            ≤ max (1 : Polynomial ℤ).natDegree (X : Polynomial ℤ).natDegree := natDegree_sub_le _ _
          _ ≤ 1 := by simp
      exact Nat.mul_le_mul_left _ this |>.trans (by simp)
    exact (natDegree_mul_le).trans (by omega)
  have heval : Polynomial.aeval z P =
      ∑ j ∈ range (n + 1), (P.coeff j : ℂ) * z ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
    refine sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def]
  have hlhs : Polynomial.aeval z P = (1 + z) ^ (n - w) * (1 - z) ^ w := by
    simp only [P, map_mul, map_pow, map_add, map_sub, map_one, aeval_X, map_ofNat]
    ring
  rw [← hlhs, heval]
  refine sum_congr rfl fun j _ => ?_
  have hc := TauCeti.coeff_krawtchouk_generating 2 n j w
  have hcast : (Real.krawtchoukEval 2 n j w : ℂ) = ((TauCeti.krawtchouk 2 n j w : ℤ) : ℂ) := by
    have hr := Real.krawtchoukEval_natCast 2 n j w
    norm_num at hr
    rw [hr]
    exact Complex.ofReal_intCast _
  rw [hcast]
  have hc' : P.coeff j = TauCeti.krawtchouk 2 n j w := hc
  rw [hc']

/-- **Proposition (`prop:Harm-bound-H`, exponential form)**: for all `n ≥ 1`, `ℓ ≤ n`, and `w ≤ n`,
`|K_n(ℓ, w)| ≤ 2^((n / 2) * (1 + H(ℓ / n) - H(w / n)))`. -/
theorem abs_krawtchoukEval_two_le_two_rpow {n ℓ w : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hw : w ≤ n) :
    |Real.krawtchoukEval 2 n ℓ w| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) *
        (1 + Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) - Real.qaryEntropyReal 2 ((w : ℝ) / n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hH_le1 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.qaryEntropyReal 2 x ≤ 1 := by
    rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
      zero_add, div_le_one (Real.log_pos one_lt_two)]
    exact Real.binEntropy_le_log_two
  -- Handle boundary cases `ℓ = 0`, `ℓ = n`, `w = 0`, `w = n`
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    rw [Real.krawtchoukEval_zero_deg, abs_one, Nat.cast_zero, zero_div, Real.qaryEntropyReal_zero,
      add_zero]
    refine Real.one_le_rpow one_le_two (mul_nonneg (by positivity) ?_)
    linarith [hH_le1 ((w : ℝ) / n) (by positivity) ((div_le_one hn_pos).2 (Nat.cast_le.2 hw))]
  by_cases hℓn : ℓ = n
  · rw [hℓn]
    have hKn : |Real.krawtchoukEval 2 n n w| = 1 := by
      have h1 : Real.krawtchoukEval 2 n n w = (-1 : ℝ) ^ w := by
        obtain ⟨x, hx⟩ := weightLayer_nonempty hw
        rw [← mem_weightLayer.1 hx, ← sum_powersetCard_chi_eq_krawtchoukEval,
          show (univ : Finset (Fin n)).powersetCard n = {univ} by
            simpa using powersetCard_self (univ : Finset (Fin n)),
          sum_singleton, chi]
        calc ∏ i : Fin n, (-1 : ℝ) ^ (x i).toNat
            = (-1 : ℝ) ^ ∑ i : Fin n, (x i).toNat := prod_pow_eq_pow_sum _ _ _
          _ = (-1 : ℝ) ^ weight x := by rw [weight_eq_sum_toNat]
      rw [h1, abs_pow, abs_neg, abs_one, one_pow]
    rw [hKn, div_self hn_pos.ne', binEntropy2_one, add_zero]
    refine Real.one_le_rpow one_le_two (mul_nonneg (by positivity) ?_)
    linarith [hH_le1 ((w : ℝ) / n) (by positivity) ((div_le_one hn_pos).2 (Nat.cast_le.2 hw))]
  by_cases hw0 : w = 0
  · subst hw0
    rw [Real.krawtchoukEval_zero_wt, show (2 : ℝ) - 1 = 1 by norm_num, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_zero, zero_div, Real.qaryEntropyReal_zero,
      sub_zero]
    refine (choose_le_two_rpow_mul_binEntropy2 hn hℓ).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hle1 := hH_le1 ((ℓ : ℝ) / n) (by positivity) ((div_le_one hn_pos).2 (Nat.cast_le.2 hℓ))
    nlinarith
  by_cases hwn : w = n
  · rw [hwn]
    have hcompl := krawtchoukEval_two_sub (n := n) (ℓ := ℓ) (w := 0) (Nat.zero_le n)
    rw [Nat.sub_zero, Real.krawtchoukEval_zero_wt, show (2 : ℝ) - 1 = 1 by norm_num, one_pow,
      mul_one] at hcompl
    rw [hcompl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), div_self hn_pos.ne', binEntropy2_one, sub_zero]
    refine (choose_le_two_rpow_mul_binEntropy2 hn hℓ).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hle1 := hH_le1 ((ℓ : ℝ) / n) (by positivity) ((div_le_one hn_pos).2 (Nat.cast_le.2 hℓ))
    nlinarith
  -- Interior case: `0 < ℓ < n` and `0 < w < n`
  have hℓ_lt : ℓ < n := lt_of_le_of_ne hℓ hℓn
  have hw_lt : w < n := lt_of_le_of_ne hw hwn
  set α : ℝ := (w : ℝ) / n
  set β : ℝ := (ℓ : ℝ) / n
  have hα0 : 0 < α := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hw0)) hn_pos
  have hα1 : 0 < 1 - α := by
    have : 1 - α = ((n : ℝ) - w) / n := by simp [α]; field_simp [hn_pos.ne']
    rw [this]; exact div_pos (by have : (w : ℝ) < n := Nat.cast_lt.2 hw_lt; linarith) hn_pos
  have hβ0 : 0 < β := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hℓ0)) hn_pos
  have hβ1 : 0 < 1 - β := by
    have : 1 - β = ((n : ℝ) - ℓ) / n := by simp [β]; field_simp [hn_pos.ne']
    rw [this]; exact div_pos (by have : (ℓ : ℝ) < n := Nat.cast_lt.2 hℓ_lt; linarith) hn_pos
  set r : ℝ := Real.sqrt (β / (1 - β))
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hβ0 hβ1)
  have hr_sq : r ^ 2 = β / (1 - β) := Real.sq_sqrt (div_nonneg hβ0.le hβ1.le)
  -- Discrete Fourier inversion over `M = n + 1` roots of unity
  set M : ℕ := n + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.succ_pos n)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ_norm : ‖ζ‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (M : ℂ)) = ((2 * Real.pi / M : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) by rw [← harg]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_pow_M : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (M : ℂ) * (2 * ↑Real.pi * Complex.I / ↑M) = 2 * ↑Real.pi * Complex.I := by
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      field_simp [hMne]
    rw [hmul]
    exact Complex.exp_two_pi_mul_I
  have hζ_pow_ne_one : ∀ d : ℕ, 0 < d → d < M → ζ ^ d ≠ 1 := by
    intro d hd0 hdM hEq
    rw [← Complex.exp_nat_mul] at hEq
    rw [Complex.exp_eq_one_iff] at hEq
    obtain ⟨k, hk⟩ := hEq
    have hre : ((d : ℝ) / M) = (k : ℝ) := by
      have hI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (d : ℂ) / M * (2 * ↑Real.pi * Complex.I) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        calc (d : ℂ) / M * (2 * ↑Real.pi * Complex.I)
            = (d : ℂ) * (2 * ↑Real.pi * Complex.I / M) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      have h2 := mul_right_cancel₀ hI h1
      have h3 := congrArg Complex.re h2
      simpa using h3
    have hlt1 : (d : ℝ) / M < 1 := (div_lt_one hM_pos).2 (Nat.cast_lt.2 hdM)
    have hgt0 : 0 < (d : ℝ) / M := div_pos (Nat.cast_pos.2 hd0) hM_pos
    have hk0 : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := hre ▸ hgt0
      exact_mod_cast this
    have hk1 : k < 1 := by
      have : (k : ℝ) < (1 : ℝ) := hre ▸ hlt1
      exact_mod_cast this
    omega
  have hsum_root : ∀ j ∈ range M,
      ∑ m ∈ range M, ζ ^ (m * (j + (M - ℓ))) = if j = ℓ then (M : ℂ) else 0 := by
    intro j hj
    have hjM : j < M := mem_range.1 hj
    have hpow_m (m : ℕ) : ζ ^ (m * (j + (M - ℓ))) = (ζ ^ (j + (M - ℓ))) ^ m := by
      rw [mul_comm, pow_mul]
    simp_rw [hpow_m]
    by_cases hjl : j = ℓ
    · rw [hjl]
      have h1 : ζ ^ (ℓ + (M - ℓ)) = 1 := by rw [Nat.add_sub_of_le (by omega)]; exact hζ_pow_M
      simp [h1]
    · simp only [hjl, ↓reduceIte]
      set ω : ℂ := ζ ^ (j + (M - ℓ))
      have hωM : ω ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_pow_M, one_pow]
      have hω_ne : ω ≠ 1 := by
        have hrem : ω = ζ ^ ((j + (M - ℓ)) % M) := by
          have hdiv := Nat.div_add_mod (j + (M - ℓ)) M
          conv_lhs => rw [show ω = ζ ^ (M * ((j + (M - ℓ)) / M) + (j + (M - ℓ)) % M) by
            rw [hdiv]]
          rw [pow_add, pow_mul, hζ_pow_M, one_pow, one_mul]
        rw [hrem]
        have hmod_lt : (j + (M - ℓ)) % M < M := Nat.mod_lt _ (Nat.succ_pos n)
        have hmod_pos : 0 < (j + (M - ℓ)) % M := by
          by_contra h0
          have hm0 : (j + (M - ℓ)) % M = 0 := Nat.eq_zero_of_not_pos h0
          have hdvd : M ∣ j + (M - ℓ) := Nat.dvd_of_mod_eq_zero hm0
          rcases hdvd with ⟨q, hq⟩
          have hbound : j + (M - ℓ) < 2 * M := by omega
          have hpos' : 0 < j + (M - ℓ) := by omega
          have hq1 : q = 1 := by
            rcases Nat.lt_trichotomy q 1 with hq0 | hqeq | hq2
            · have : q = 0 := by omega
              subst this; simp at hq; omega
            · exact hqeq
            · have : 2 * M ≤ M * q := by nlinarith
              omega
          rw [hq1, mul_one] at hq
          omega
        exact hζ_pow_ne_one _ hmod_pos hmod_lt
      have hgeom := mul_geom_sum ω M
      rw [hωM, sub_self] at hgeom
      exact mul_left_cancel₀ (sub_ne_zero.2 hω_ne) (by simpa using hgeom)
  -- Express `K_n(ℓ, w)` via the average over `z_m = r * ζ^m`
  have hinv : (M : ℂ) * (r : ℂ) ^ ℓ * (Real.krawtchoukEval 2 n ℓ w : ℂ) =
      ∑ m ∈ range M,
        (1 + (r : ℂ) * ζ ^ m) ^ (n - w) * (1 - (r : ℂ) * ζ ^ m) ^ w *
          ζ ^ (m * (M - ℓ)) := by
    have hexpand (m : ℕ) :
        (1 + (r : ℂ) * ζ ^ m) ^ (n - w) * (1 - (r : ℂ) * ζ ^ m) ^ w * ζ ^ (m * (M - ℓ)) =
        ∑ j ∈ range M, (Real.krawtchoukEval 2 n j w : ℂ) * (r : ℂ) ^ j *
          ζ ^ (m * (j + (M - ℓ))) := by
      rw [complex_krawtchouk_generating hw, sum_mul]
      change (∑ j ∈ range M, _) = _
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← mul_add, ← mul_assoc]
    simp_rw [hexpand]
    rw [sum_comm]
    symm
    calc ∑ j ∈ range M, ∑ m ∈ range M,
            (Real.krawtchoukEval 2 n j w : ℂ) * (r : ℂ) ^ j * ζ ^ (m * (j + (M - ℓ)))
        = ∑ j ∈ range M, (Real.krawtchoukEval 2 n j w : ℂ) * (r : ℂ) ^ j *
            ∑ m ∈ range M, ζ ^ (m * (j + (M - ℓ))) := by
          refine sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      _ = ∑ j ∈ range M, (Real.krawtchoukEval 2 n j w : ℂ) * (r : ℂ) ^ j *
            (if j = ℓ then (M : ℂ) else 0) :=
          sum_congr rfl fun j hj => by rw [hsum_root j hj]
      _ = (M : ℂ) * (r : ℂ) ^ ℓ * (Real.krawtchoukEval 2 n ℓ w : ℂ) := by
          rw [sum_eq_single ℓ]
          · simp; ring
          · intro j _ hjl; simp [hjl]
          · intro hmem; exact absurd (mem_range.2 (Nat.lt_succ_of_le hℓ)) hmem
  -- Pointwise bound for every `z : ℂ` with `‖z‖ = r`
  have hpt : ∀ z : ℂ, ‖z‖ = r →
      ‖1 + z‖ ^ (n - w) * ‖1 - z‖ ^ w / r ^ ℓ ≤
        (2 : ℝ) ^ (((n : ℝ) / 2) * (1 + Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α)) := by
    intro z hz
    have hpara : ‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 = 2 + 2 * r ^ 2 := by
      rw [← hz, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα1.le hα0.le
      (div_nonneg (sq_nonneg ‖1 + z‖) hα1.le) (div_nonneg (sq_nonneg ‖1 - z‖) hα0.le)
      (by ring)
    rw [mul_div_cancel₀ _ hα1.ne', mul_div_cancel₀ _ hα0.ne', hpara] at hamgm
    -- Multiply by `(1 - α)^(1 - α) * α^α`
    have hmul : ‖1 + z‖ ^ (2 * (1 - α)) * ‖1 - z‖ ^ (2 * α) ≤
        (2 + 2 * r ^ 2) * ((1 - α) ^ (1 - α) * α ^ α) := by
      have h1 : (‖1 + z‖ ^ 2 / (1 - α)) ^ (1 - α) * (1 - α) ^ (1 - α) =
          ‖1 + z‖ ^ (2 * (1 - α)) := by
        rw [Real.div_rpow (sq_nonneg _) hα1.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hα1 _).ne',
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      have h2 : (‖1 - z‖ ^ 2 / α) ^ α * α ^ α = ‖1 - z‖ ^ (2 * α) := by
        rw [Real.div_rpow (sq_nonneg _) hα0.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hα0 _).ne',
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      have hprod_pos : 0 < (1 - α) ^ (1 - α) * α ^ α :=
        mul_pos (Real.rpow_pos_of_pos hα1 _) (Real.rpow_pos_of_pos hα0 _)
      calc ‖1 + z‖ ^ (2 * (1 - α)) * ‖1 - z‖ ^ (2 * α)
          = ((‖1 + z‖ ^ 2 / (1 - α)) ^ (1 - α) * (‖1 - z‖ ^ 2 / α) ^ α) *
              ((1 - α) ^ (1 - α) * α ^ α) := by rw [← h1, ← h2]; ring
        _ ≤ (2 + 2 * r ^ 2) * ((1 - α) ^ (1 - α) * α ^ α) :=
            mul_le_mul_of_nonneg_right hamgm hprod_pos.le
    -- Raise both sides to `n / 2` and divide by `r ^ ℓ`
    have hpow_n := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    have hlhs_eq : (‖1 + z‖ ^ (2 * (1 - α)) * ‖1 - z‖ ^ (2 * α)) ^ ((n : ℝ) / 2) =
        ‖1 + z‖ ^ (n - w) * ‖1 - z‖ ^ w := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      have he1 : 2 * (1 - α) * ((n : ℝ) / 2) = ((n - w : ℕ) : ℝ) := by
        rw [Nat.cast_sub hw]; simp [α]; field_simp [hn_pos.ne']
      have he2 : 2 * α * ((n : ℝ) / 2) = (w : ℝ) := by
        simp [α]; field_simp [hn_pos.ne']
      rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
    rw [hlhs_eq] at hpow_n
    have hr_pow : r ^ ℓ = ((r ^ 2) ^ β) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_mul (sq_nonneg r),
        show r ^ 2 = r ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
      have he : (2 : ℝ) * (β * ((n : ℝ) / 2)) = (ℓ : ℝ) := by
        simp [β]; field_simp [hn_pos.ne']
      rw [he, Real.rpow_natCast]
    have hbase_id : (2 + 2 * r ^ 2) * ((1 - α) ^ (1 - α) * α ^ α) / (r ^ 2) ^ β =
        (2 : ℝ) ^ (1 + Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α) := by
      have h1 : 2 + 2 * r ^ 2 = 2 / (1 - β) := by
        rw [hr_sq]; field_simp [hβ1.ne']; ring
      have h2 : (r ^ 2) ^ β = β ^ β / (1 - β) ^ β := by
        rw [hr_sq, Real.div_rpow hβ0.le hβ1.le]
      have h3 : (2 / (1 - β)) / (β ^ β / (1 - β) ^ β) = 2 / (β ^ β * (1 - β) ^ (1 - β)) := by
        have h1b : (1 - β) ^ β * (1 - β) ^ (1 - β) = (1 - β) := by
          rw [← Real.rpow_add hβ1, add_sub_cancel, Real.rpow_one]
        have hp1 : (1 - β) ^ β ≠ 0 := (Real.rpow_pos_of_pos hβ1 _).ne'
        have hp2 : (1 - β) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hβ1 _).ne'
        have hp3 : β ^ β ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
        field_simp [hβ1.ne', hp1, hp2, hp3]
        exact h1b
      have hHpow (p : ℝ) (hp0 : 0 < p) (hp1 : 0 < 1 - p) :
          p ^ p * (1 - p) ^ (1 - p) = (2 : ℝ) ^ (-Real.qaryEntropyReal 2 p) := by
        rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
          zero_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog_def]
        rw [Real.rpow_def_of_pos two_pos]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        have hexp : Real.log 2 * -((-p * Real.log p + -(1 - p) * Real.log (1 - p)) /
            Real.log 2) = p * Real.log p + (1 - p) * Real.log (1 - p) := by
          field_simp [hlog2]; ring
        rw [hexp, Real.exp_add, mul_comm p, mul_comm (1 - p),
          ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos hp1]
      rw [h1, h2, mul_div_right_comm, h3, mul_comm ((1 - α) ^ (1 - α)),
        hHpow α hα0 hα1, hHpow β hβ0 hβ1]
      rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg,
        show (2 : ℝ) * (2 : ℝ) ^ Real.qaryEntropyReal 2 β =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ Real.qaryEntropyReal 2 β by rw [Real.rpow_one],
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, sub_eq_add_neg]
    calc ‖1 + z‖ ^ (n - w) * ‖1 - z‖ ^ w / r ^ ℓ
        ≤ ((2 + 2 * r ^ 2) * ((1 - α) ^ (1 - α) * α ^ α)) ^ ((n : ℝ) / 2) /
            ((r ^ 2) ^ β) ^ ((n : ℝ) / 2) := by
          rw [hr_pow]
          exact div_le_div_of_nonneg_right hpow_n (by positivity)
      _ = ((2 + 2 * r ^ 2) * ((1 - α) ^ (1 - α) * α ^ α) / (r ^ 2) ^ β) ^ ((n : ℝ) / 2) := by
          rw [← Real.div_rpow (by positivity) (by positivity)]
      _ = (2 : ℝ) ^ (((n : ℝ) / 2) *
            (1 + Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α)) := by
          rw [hbase_id, ← Real.rpow_mul two_pos.le, mul_comm]
  -- Apply triangle inequality to `hinv`
  have hnorm := congrArg norm hinv
  have hlhs_norm : ‖(M : ℂ) * (r : ℂ) ^ ℓ * (Real.krawtchoukEval 2 n ℓ w : ℂ)‖ =
      (M : ℝ) * r ^ ℓ * |Real.krawtchoukEval 2 n ℓ w| := by
    simp [abs_of_pos hr_pos]
  rw [hlhs_norm] at hnorm
  have hsum_bound :
      ‖∑ m ∈ range M,
          (1 + (r : ℂ) * ζ ^ m) ^ (n - w) * (1 - (r : ℂ) * ζ ^ m) ^ w *
            ζ ^ (m * (M - ℓ))‖ ≤
        (M : ℝ) * r ^ ℓ *
          (2 : ℝ) ^ (((n : ℝ) / 2) * (1 +
            Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α)) := by
    calc _ ≤ ∑ m ∈ range M,
              ‖(1 + (r : ℂ) * ζ ^ m) ^ (n - w) * (1 - (r : ℂ) * ζ ^ m) ^ w *
                ζ ^ (m * (M - ℓ))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ range M, r ^ ℓ *
            (2 : ℝ) ^ (((n : ℝ) / 2) * (1 +
              Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α)) := by
          refine sum_le_sum fun m _ => ?_
          have hzm : ‖(r : ℂ) * ζ ^ m‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
              norm_pow, hζ_norm, one_pow, mul_one]
          have hterm : ‖(1 + (r : ℂ) * ζ ^ m) ^ (n - w) * (1 - (r : ℂ) * ζ ^ m) ^ w *
              ζ ^ (m * (M - ℓ))‖ =
              ‖1 + (r : ℂ) * ζ ^ m‖ ^ (n - w) * ‖1 - (r : ℂ) * ζ ^ m‖ ^ w := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hζ_norm, one_pow, mul_one]
          rw [hterm]
          have hle := hpt ((r : ℂ) * ζ ^ m) hzm
          rw [div_le_iff₀ (pow_pos hr_pos ℓ)] at hle
          linarith
      _ = (M : ℝ) * r ^ ℓ *
            (2 : ℝ) ^ (((n : ℝ) / 2) *
              (1 + Real.qaryEntropyReal 2 β - Real.qaryEntropyReal 2 α)) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  rw [← hnorm] at hsum_bound
  exact le_of_mul_le_mul_left hsum_bound (mul_pos hM_pos (pow_pos hr_pos ℓ))

/-- **Proposition (`prop:Harm-bound-H`, logarithmic form)**: for all `n ≥ 1`, `ℓ ≤ n`, `w ≤ n`,
if `K_n(ℓ, w) ≠ 0`, then `log_2 |K_n(ℓ, w)| ≤ (n / 2) * (1 + H(ℓ / n) - H(w / n))`. -/
theorem logb_abs_krawtchoukEval_two_le {n ℓ w : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hw : w ≤ n)
    (hne : Real.krawtchoukEval 2 n ℓ w ≠ 0) :
    Real.logb 2 |Real.krawtchoukEval 2 n ℓ w| ≤
      ((n : ℝ) / 2) *
        (1 + Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) - Real.qaryEntropyReal 2 ((w : ℝ) / n)) := by
  have h := abs_krawtchoukEval_two_le_two_rpow hn hℓ hw
  have hlog := Real.logb_le_logb_of_le one_lt_two (abs_pos.2 hne) h
  rwa [Real.logb_rpow two_pos one_lt_two.ne'] at hlog

/-- Quadratic lower bound on binary entropy: `H(1/2 + γ) ≥ 1 - 4 γ^2` for `γ ∈ [-1/2, 1/2]`. -/
theorem one_sub_four_sq_le_binEntropy2 {γ : ℝ} (hγ0 : -(1 / 2) ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    1 - 4 * γ ^ 2 ≤ Real.qaryEntropyReal 2 (1 / 2 + γ) := by
  -- Reduce to `γ ∈ [0, 1/2]` by symmetry `H(1 - x) = H(x)`
  suffices hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Real.log 2 * (1 - 4 * t ^ 2) ≤ Real.binEntropy (1 / 2 + t) by
    have habs : 0 ≤ |γ| ∧ |γ| ≤ 1 / 2 := ⟨abs_nonneg γ, abs_le.2 ⟨hγ0, hγ1⟩⟩
    have hmain := hpos |γ| habs.1 habs.2
    rw [sq_abs] at hmain
    have hsym : Real.binEntropy (1 / 2 + |γ|) = Real.binEntropy (1 / 2 + γ) := by
      rcases le_or_gt 0 γ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
        congr 2 <;> ring
    rw [hsym] at hmain
    rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
      zero_add, le_div_iff₀ (Real.log_pos one_lt_two)]
    linarith
  intro t ht0 ht1
  -- Set `g u = binEntropy (1/2 + u) - log 2 * (1 - 4 u^2)` on `[0, 1/2]`
  let g : ℝ → ℝ := fun u => Real.binEntropy (1 / 2 + u) - Real.log 2 * (1 - 4 * u ^ 2)
  let g' : ℝ → ℝ := fun u => Real.log (1 / 2 - u) - Real.log (1 / 2 + u) + 8 * Real.log 2 * u
  let g'' : ℝ → ℝ := fun u => -1 / (1 / 2 - u) - 1 / (1 / 2 + u) + 8 * Real.log 2
  have hg0 : g 0 = 0 := by
    simp only [g, add_zero, sq, mul_zero, sub_zero, mul_one]
    have h12 : Real.binEntropy (1 / 2) = Real.log 2 := by
      have hq := Real.qaryEntropyReal_two_half
      rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
        zero_add, div_eq_one_iff_eq (Real.log_pos one_lt_two).ne'] at hq
      exact hq
    linarith
  have hg12 : g (1 / 2) = 0 := by
    simp only [g]
    norm_num
  have hg_cont : Continuous g := by
    change Continuous (fun u => Real.binEntropy (1 / 2 + u) - Real.log 2 * (1 - 4 * u ^ 2))
    fun_prop
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (g' u) u := by
    intro u hu
    have hu1 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 / 2 + u ≠ 1 := by linarith [hu.2]
    have h1 : HasDerivAt (fun x => Real.binEntropy (1 / 2 + x))
        ((Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) * 1) u :=
      (Real.hasDerivAt_binEntropy hu1 hu2).comp u ((hasDerivAt_id u).const_add (1 / 2))
    have h2 : HasDerivAt (fun x => Real.log 2 * (1 - 4 * x ^ 2))
        (Real.log 2 * (0 - 4 * (2 * u ^ (2 - 1)))) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 4)).const_mul (Real.log 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [g', show (2 : ℕ) - 1 = 1 from rfl, pow_one, show 1 - (1 / 2 + u) = 1 / 2 - u by ring]
    ring
  have hg'_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g' (g'' u) u := by
    intro u hu
    have hp1 : 1 / 2 - u ≠ 0 := by linarith [hu.2]
    have hp2 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
    have h1 : HasDerivAt (fun x => Real.log (1 / 2 - x)) ((1 / 2 - u)⁻¹ * (-1)) u := by
      have ha : HasDerivAt (fun x => (1 / 2 : ℝ) - x) (-1) u :=
        ((hasDerivAt_const u (1 / 2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact (Real.hasDerivAt_log hp1).comp u ha
    have h2 : HasDerivAt (fun x => Real.log (1 / 2 + x)) ((1 / 2 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hp2).comp u ((hasDerivAt_id u).const_add (1 / 2))
    have h3 : HasDerivAt (fun x => 8 * Real.log 2 * x) (8 * Real.log 2 * 1) u :=
      (hasDerivAt_id u).const_mul (8 * Real.log 2)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    simp only [g'']
    field_simp [hp1, hp2]
  -- Critical point `c = √(1 - 1 / (2 log 2)) / 2 ∈ (0, 1/2)` where `g''(c) = 0`
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1_sub_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  set c : ℝ := Real.sqrt (1 - 1 / (2 * Real.log 2)) / 2
  have hc0 : 0 < c := div_pos (Real.sqrt_pos.2 h1_sub_pos) two_pos
  have hc12 : c < 1 / 2 := by
    have hsq1 : Real.sqrt (1 - 1 / (2 * Real.log 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      have : 0 < 1 / (2 * Real.log 2) := by positivity
      linarith
    dsimp only [c]; linarith
  have hc_sq : 4 * c ^ 2 = 1 - 1 / (2 * Real.log 2) := by
    simp only [c, div_pow, Real.sq_sqrt h1_sub_pos.le]
    ring
  have hg''_sign : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (u ≤ c → 0 ≤ g'' u) ∧ (c ≤ u → g'' u ≤ 0) := by
    intro u hu
    have hp1 : 0 < 1 / 2 - u := by linarith [hu.2]
    have hp2 : 0 < 1 / 2 + u := by linarith [hu.1]
    have hden : 0 < 1 - 4 * u ^ 2 := by nlinarith
    have hrewrite : g'' u = (8 * Real.log 2 * (1 - 4 * u ^ 2) - 4) / (1 - 4 * u ^ 2) := by
      have hsum : -1 / (1 / 2 - u) - 1 / (1 / 2 + u) = -4 / (1 - 4 * u ^ 2) := by
        rw [div_sub_div _ _ hp1.ne' hp2.ne', div_eq_div_iff (mul_ne_zero hp1.ne' hp2.ne') hden.ne']
        ring
      simp only [g'', hsum]
      rw [eq_div_iff hden.ne']
      field_simp [hden.ne']
      ring
    rw [hrewrite]
    constructor
    · intro huc
      refine div_nonneg ?_ hden.le
      have hsq : u ^ 2 ≤ c ^ 2 := sq_le_sq.2 (by rw [abs_of_pos hu.1, abs_of_pos hc0]; exact huc)
      have h2l : 0 < 2 * Real.log 2 := by linarith
      have : 8 * Real.log 2 * (1 - 4 * c ^ 2) = 4 := by
        rw [hc_sq]; field_simp [h2l.ne']; ring
      nlinarith
    · intro hcu
      refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
      have hsq : c ^ 2 ≤ u ^ 2 := sq_le_sq.2 (by rw [abs_of_pos hu.1, abs_of_pos hc0]; exact hcu)
      have h2l : 0 < 2 * Real.log 2 := by linarith
      have : 8 * Real.log 2 * (1 - 4 * c ^ 2) = 4 := by
        rw [hc_sq]; field_simp [h2l.ne']; ring
      nlinarith
  have hg'_cont : ContinuousOn g' (Set.Ico 0 (1 / 2)) := by
    intro u hu
    have hp1 : 1 / 2 - u ≠ 0 := by linarith [hu.2]
    have hp2 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
    refine ContinuousAt.continuousWithinAt ?_
    exact (((Real.continuousAt_log hp1).comp (continuousAt_const.sub continuousAt_id)).sub
      ((Real.continuousAt_log hp2).comp (continuousAt_const.add continuousAt_id))).add
      (continuousAt_const.mul continuousAt_id)
  -- `g'` is increasing on `[0, c]` with `g' 0 = 0`, so `g' ≥ 0` on `[0, c]`, hence `g` increases on
  -- `[0, c]`
  have hg'_mono : MonotoneOn g' (Set.Icc 0 c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
      (hg'_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hc12⟩)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hg'_deriv u ⟨hu.1, hu.2.trans hc12⟩).hasDerivWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hg''_sign u ⟨hu.1, hu.2.trans hc12⟩).1 hu.2.le)
  have hg'_nonneg : ∀ u ∈ Set.Icc 0 c, 0 ≤ g' u := by
    intro u hu
    have h0 : g' 0 = 0 := by simp [g']
    simpa [h0] using hg'_mono ⟨le_rfl, hc0.le⟩ hu hu.1
  have hg_mono : MonotoneOn g (Set.Icc 0 c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c) hg_cont.continuousOn
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hg_deriv u ⟨hu.1, hu.2.trans hc12⟩).hasDerivWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact hg'_nonneg u ⟨hu.1.le, hu.2.le⟩)
  -- `g'` is antitone on `[c, 1/2)`
  have hg'_anti : AntitoneOn g' (Set.Ico c (1 / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico c (1 / 2))
      (hg'_cont.mono fun u hu => ⟨hc0.le.trans hu.1, hu.2⟩)
      (fun u hu => by
        rw [interior_Ico] at hu
        exact (hg'_deriv u ⟨hc0.trans hu.1, hu.2⟩).hasDerivWithinAt)
      (fun u hu => by
        rw [interior_Ico] at hu
        exact (hg''_sign u ⟨hc0.trans hu.1, hu.2⟩).2 hu.1.le)
  -- Show `0 ≤ g t`
  suffices hgt : 0 ≤ g t by simp only [g] at hgt; linarith
  rcases le_or_gt t c with htc | hct
  · simpa [hg0] using hg_mono ⟨le_rfl, hc0.le⟩ ⟨ht0, htc⟩ ht0
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · rw [hg12]
    · rcases le_or_gt 0 (g' t) with hgt' | hgt'
      · -- `g' ≥ 0` on `[c, t]`, so `g t ≥ g c ≥ g 0 = 0`
        have hg_inc : MonotoneOn g (Set.Icc c t) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c t) hg_cont.continuousOn
            (fun u hu => by
              rw [interior_Icc] at hu
              exact (hg_deriv u ⟨hc0.trans hu.1, hu.2.trans ht_lt⟩).hasDerivWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              exact hgt'.trans (hg'_anti ⟨hu.1.le, hu.2.trans ht_lt⟩ ⟨hct.le, ht_lt⟩ hu.2.le))
        have hgc : 0 ≤ g c := by simpa [hg0] using hg_mono ⟨le_rfl, hc0.le⟩ ⟨hc0.le, le_rfl⟩ hc0.le
        exact hgc.trans (hg_inc ⟨le_rfl, hct.le⟩ ⟨hct.le, le_rfl⟩ hct.le)
      · -- `g' ≤ 0` on `[t, 1/2)`, so `g t ≥ g (1/2) = 0`
        have hg_dec : AntitoneOn g (Set.Icc t (1 / 2)) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t (1 / 2)) hg_cont.continuousOn
            (fun u hu => by
              rw [interior_Icc] at hu
              exact (hg_deriv u ⟨ht0.trans_lt hu.1, hu.2⟩).hasDerivWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              exact (hg'_anti ⟨hct.le, ht_lt⟩
                ⟨hct.le.trans hu.1.le, hu.2⟩ hu.1.le).trans hgt'.le)
        have h := hg_dec ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
        rwa [hg12] at h

/-- **Corollary (`cor:Harm-bound`)**: for all `n ≥ 1`, `ℓ ≤ n`, and `w ≤ n` (with signed sum
`t = n - 2w`), `|K_n(ℓ, w)| ≤ 2^((n / 2) * (H(ℓ / n) + t^2 / n^2))`. -/
theorem abs_krawtchoukEval_two_le_two_rpow_sq {n ℓ w : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hw : w ≤ n) :
    |Real.krawtchoukEval 2 n ℓ w| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) *
        (Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) + ((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine (abs_krawtchoukEval_two_le_two_rpow hn hℓ hw).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  set γ : ℝ := ((w : ℝ) / n) - 1 / 2
  have hγ0 : -(1 / 2) ≤ γ := by
    have : (0 : ℝ) ≤ (w : ℝ) / n := by positivity
    dsimp only [γ]; linarith
  have hγ1 : γ ≤ 1 / 2 := by
    have : (w : ℝ) / n ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 hw)
    dsimp only [γ]; linarith
  have hH := one_sub_four_sq_le_binEntropy2 hγ0 hγ1
  have harg : 1 / 2 + γ = (w : ℝ) / n := by simp [γ]
  have hsq : 4 * γ ^ 2 = ((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2 := by
    simp only [γ]
    field_simp [hn_pos.ne']
    ring
  rw [harg, hsq] at hH
  nlinarith


end Papers.arxiv_2405_13143
