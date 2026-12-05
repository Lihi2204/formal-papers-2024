module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_02077.BinaryMask
public import Papers.arxiv_2401_02077.BinaryOptimality

/-!
# Binary Cyclic Code Parameter and Pair Verification Certificates

Kernel-decidable certificate theorems for `[n, k, d]_2` binary cyclic codes and linear
`ℓ`-intersection pairs (`IsBinaryCyclicCodeSpec`, `IsBinaryCyclicPair`), supporting the
verification of Tables 1–3 in Section 4 of Somphong Jitman, *"Characterizations and Constructions
of Linear Intersection Pairs of Cyclic Codes over Finite Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.IsBinaryCyclicPair`: specification predicate for `[n, k₁, d₁]_2` and
  `[n, k₂, d₂]_2` cyclic codes over `ZMod 2` forming a linear `ℓ`-intersection pair.
* `Papers.arxiv_2401_02077.IsBinaryCyclicCodeSpec`: specification predicate for a bitmask
  `gMask` generating an `[n, k, d]_2` binary cyclic code.
* `Papers.arxiv_2401_02077.isBinaryCyclicCodeSpec_of_small_k`,
  `Papers.arxiv_2401_02077.isBinaryCyclicCodeSpec_of_d2`,
  `Papers.arxiv_2401_02077.isBinaryCyclicCodeSpec_of_d3`,
  `Papers.arxiv_2401_02077.isBinaryCyclicCodeSpec_of_d4`,
  `Papers.arxiv_2401_02077.isBinaryCyclicPair_of_specs`: decidable sufficient conditions for
  cyclic code parameters `[n, k, d]_2` and linear `ℓ`-intersection pairs.

## Source correspondence

* Supports Section 4 (`\label{sec:Numer}`, lines 402–654) of
  `main.tex` (`arXiv:2401.02077v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2401_02077

section BinaryCodeSpecifications

local instance instFactPrimeTwoBinaryCodeSpec : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Predicate stating that `g₁, g₂ ∈ (ZMod 2)[X]` are monic divisors of `X ^ n - 1` generating
distance-optimal cyclic codes `C₁` and `C₂` of parameters `[n, k₁, d₁]_2` and `[n, k₂, d₂]_2`
that form a linear `ℓ`-intersection pair. -/
def IsBinaryCyclicPair (n k₁ d₁ k₂ d₂ ℓ : ℕ) (g₁ g₂ : (ZMod 2)[X]) : Prop :=
  let C₁ := TauCeti.cyclicCodeOfGenPoly n g₁
  let C₂ := TauCeti.cyclicCodeOfGenPoly n g₂
  g₁.Monic ∧ g₂.Monic ∧
    g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧
    TauCeti.IsCyclicCode C₁ ∧ TauCeti.IsCyclicCode C₂ ∧
    Module.finrank (ZMod 2) C₁ = k₁ ∧
    Module.finrank (ZMod 2) C₂ = k₂ ∧
    (C₁ : Set (Fin n → ZMod 2)).hammingMinDist = d₁ ∧
    (C₂ : Set (Fin n → ZMod 2)).hammingMinDist = d₂ ∧
    IsOptimalBinaryLinearCode n k₁ d₁ ∧
    IsOptimalBinaryLinearCode n k₂ d₂ ∧
    IsLinearIntersectionPair C₁ C₂ ℓ

/-- Definitional unfolding of `IsBinaryCyclicPair`. -/
theorem isBinaryCyclicPair_def (n k₁ d₁ k₂ d₂ ℓ : ℕ) (g₁ g₂ : (ZMod 2)[X]) :
    IsBinaryCyclicPair n k₁ d₁ k₂ d₂ ℓ g₁ g₂ ↔
      let C₁ := TauCeti.cyclicCodeOfGenPoly n g₁
      let C₂ := TauCeti.cyclicCodeOfGenPoly n g₂
      g₁.Monic ∧ g₂.Monic ∧
        g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧
        TauCeti.IsCyclicCode C₁ ∧ TauCeti.IsCyclicCode C₂ ∧
        Module.finrank (ZMod 2) C₁ = k₁ ∧
        Module.finrank (ZMod 2) C₂ = k₂ ∧
        (C₁ : Set (Fin n → ZMod 2)).hammingMinDist = d₁ ∧
        (C₂ : Set (Fin n → ZMod 2)).hammingMinDist = d₂ ∧
        IsOptimalBinaryLinearCode n k₁ d₁ ∧
        IsOptimalBinaryLinearCode n k₂ d₂ ∧
        IsLinearIntersectionPair C₁ C₂ ℓ := Iff.rfl

/-- Specification predicate stating that bitmask `gMask` encodes a monic divisor of `X ^ n - 1`
generating a distance-optimal `[n, k, d]_2` binary cyclic code. -/
def IsBinaryCyclicCodeSpec (n k d gMask : ℕ) : Prop :=
  let g := polyOfMask gMask
  let C₀ := TauCeti.cyclicCodeOfGenPoly n g
  g.Monic ∧ g ∣ X ^ n - 1 ∧ TauCeti.IsCyclicCode C₀ ∧
    Module.finrank (ZMod 2) C₀ = k ∧
    (C₀ : Set (Fin n → ZMod 2)).hammingMinDist = d ∧
    IsOptimalBinaryLinearCode n k d

/-- Definitional unfolding of `IsBinaryCyclicCodeSpec`. -/
theorem isBinaryCyclicCodeSpec_def (n k d gMask : ℕ) :
    IsBinaryCyclicCodeSpec n k d gMask ↔
      let g := polyOfMask gMask
      let C₀ := TauCeti.cyclicCodeOfGenPoly n g
      g.Monic ∧ g ∣ X ^ n - 1 ∧ TauCeti.IsCyclicCode C₀ ∧
        Module.finrank (ZMod 2) C₀ = k ∧
        (C₀ : Set (Fin n → ZMod 2)).hammingMinDist = d ∧
        IsOptimalBinaryLinearCode n k d := Iff.rfl

private lemma le_hammingMinDist_of_cyclicCode {n d : ℕ} {g : (ZMod 2)[X]}
    (hC : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hwt : ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n g, v ≠ 0 → d ≤ hammingNorm v) :
    d ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → ZMod 2)).hammingMinDist := by
  set C₀ := TauCeti.cyclicCodeOfGenPoly n g
  have hE_ne : C₀.toAddSubgroup ≠ ⊥ := fun h ↦
    hC (Submodule.ext fun x ↦ SetLike.ext_iff.mp h x)
  rw [show (C₀ : Set (Fin n → ZMod 2)) = (C₀.toAddSubgroup : Set (Fin n → ZMod 2)) from rfl,
    Set.le_hammingMinDist_iff_hammingNorm hE_ne]
  exact hwt

private lemma hammingMinDist_le_of_mask_witness {n d gMask wQuotMask : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ 18)
    (hw_deg : wQuotMask.log2 + gMask.log2 ≤ 18)
    (hw_lt : gf2MulMask wQuotMask gMask < 2 ^ n)
    (hw_pos : 0 < gf2MulMask wQuotMask gMask)
    (hw_wt : bitPopcount n (gf2MulMask wQuotMask gMask) = d) :
    (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) :
      Set (Fin n → ZMod 2)).hammingMinDist ≤ d := by
  have _ : NeZero n := ⟨by omega⟩
  set wMask := gf2MulMask wQuotMask gMask
  set w := polyOfMask wMask
  have hw_poly_deg : w.degree < (n : WithBot ℕ) := degree_polyOfMask_lt hw_lt
  have hw20 : wMask < 2 ^ 20 := lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have heq := polyOfMask_inj_of_lt hw20 (by decide) (h0.trans polyOfMask_zero.symm)
    omega
  have hw_dvd : polyOfMask gMask ∣ w := by
    refine ⟨polyOfMask wQuotMask, ?_⟩
    dsimp [w, wMask]
    rw [polyOfMask_gf2MulMask_auto hw_deg, mul_comm]
  let v := TauCeti.polyToCodeword n w
  have hv_mem : v ∈ TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hw_poly_deg hw_dvd
  have hv_ne : v ≠ 0 := fun h ↦ by
    apply hw0
    have h1 := congrArg TauCeti.codewordToPoly h
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hw_poly_deg, map_zero] at h1
    exact h1
  obtain ⟨m, hm_lt, hm_eq, hm_wt⟩ := word_to_polyOfMask (by omega) v
  have hm20 : m < 2 ^ 20 := lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_wMask : m = wMask := polyOfMask_inj_of_lt hm20 hw20
    (hm_eq.symm.trans (TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hw_poly_deg))
  have hv_wt : hammingNorm v = d := by rw [hm_wt, hm_wMask, hw_wt]
  rw [← hv_wt]
  exact Set.hammingMinDist_le_hammingNorm
    (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask)).zero_mem hv_mem hv_ne

private lemma le_hammingMinDist_of_small_k {n k d gMask : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ 18) (hk : k ≤ 9) (hkn : k ≤ n)
    (hlo : 2 ^ (n - k) ≤ gMask) (hhi : gMask < 2 ^ (n - k + 1))
    (hC : TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) ≠ ⊥)
    (hc : ∀ q ∈ Finset.Ico 1 (2 ^ k), d ≤ bitPopcount n (gf2MulMask q gMask)) :
    d ≤ (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) :
      Set (Fin n → ZMod 2)).hammingMinDist := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hg_mon, hg_deg, _⟩ := polyOfMask_spec (by omega) hlo hhi
  refine le_hammingMinDist_of_cyclicCode hC fun v hv hv0 ↦ ?_
  obtain ⟨m, hm_lt, hm_eq, hm_wt⟩ := word_to_polyOfMask (by omega) v
  obtain ⟨qPoly, hqPoly⟩ := (hm_eq ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv :
    polyOfMask gMask ∣ polyOfMask m)
  have hm20 : m < 2 ^ 20 := lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hv0 (TauCeti.codewordToPoly_injective (by rw [hm_eq, polyOfMask_zero, map_zero]))
  have hm_ne : polyOfMask m ≠ 0 := fun h0 ↦
    hm0 (polyOfMask_inj_of_lt hm20 (by decide) (h0.trans polyOfMask_zero.symm))
  have hq0 : qPoly ≠ 0 := fun h0 ↦ hm_ne (by rw [hqPoly, h0, mul_zero])
  have hm_deg_lt : (polyOfMask m).degree < (n : WithBot ℕ) :=
    degree_polyOfMask_lt hm_lt
  have hq_deg_lt : qPoly.degree < (k : WithBot ℕ) := by
    rw [hqPoly, mul_comm, Polynomial.Monic.degree_mul hg_mon,
      Polynomial.degree_eq_natDegree hg_mon.ne_zero, hg_deg,
      Polynomial.degree_eq_natDegree hq0] at hm_deg_lt
    rw [Polynomial.degree_eq_natDegree hq0]
    norm_cast at hm_deg_lt ⊢
    omega
  obtain ⟨q, hq_lt, hq_eq⟩ := polyOfMask_lt_pow_deg (by omega) hq_deg_lt
  have hq_pos : 0 < q := by
    by_contra hq0'
    have hqz : q = 0 := by omega
    rw [hqz, polyOfMask_zero] at hq_eq
    exact hq0 hq_eq
  have hmul : polyOfMask (gf2MulMask q gMask) = polyOfMask m := by
    rw [polyOfMask_gf2MulMask (da := k) (db := n - k + 1) (by omega) hq_lt hhi, ← hq_eq, hqPoly,
      mul_comm]
  have hmul20 : gf2MulMask q gMask < 2 ^ 20 :=
    lt_of_lt_of_le (gf2MulMask_lt_two_pow hq_lt hhi)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_eq_mul : m = gf2MulMask q gMask := polyOfMask_inj_of_lt hm20 hmul20 hmul.symm
  rw [hm_wt, hm_eq_mul]
  exact hc q (Finset.mem_Ico.mpr ⟨hq_pos, hq_lt⟩)

private lemma isCoprime_X_of_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) : IsCoprime g (X : F[X]) := by
  have hg0 : g.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hnotX : ¬ (X : F[X]) ∣ g := fun hXg ↦
    hg0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hXg (by simp))
  exact (Polynomial.irreducible_X.prime.coprime_iff_not_dvd.mpr hnotX).symm

private lemma two_le_hammingMinDist_of_dvd_X_pow_sub_one {n : ℕ} [NeZero n]
    {g : (ZMod 2)[X]} (hg : g ∣ X ^ n - 1) (hdeg : 1 ≤ g.natDegree)
    (hC : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥) :
    2 ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → ZMod 2)).hammingMinDist := by
  refine le_hammingMinDist_of_cyclicCode hC fun v hv hv0 ↦ ?_
  have hwt_pos : 0 < hammingNorm v := Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hv0)
  by_contra hlt2
  have hwt1 : hammingNorm v = 1 := by omega
  rw [hammingNorm, Finset.card_eq_one] at hwt1
  obtain ⟨i₀, hi₀⟩ := hwt1
  have hv_i₀ : v i₀ = 1 := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (zmod2_eq_zero_or_one (v i₀)).resolve_left (Finset.mem_filter.mp hmem).2
  have hv_ne : ∀ j : Fin n, j ≠ i₀ → v j = 0 := fun j hj ↦ by
    by_contra hj0
    have hmem : j ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hj hmem
  have hcw : TauCeti.codewordToPoly v = X ^ (i₀ : ℕ) := by
    change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = X ^ (i₀ : ℕ)
    rw [Finset.sum_eq_single i₀]
    · simp [hv_i₀, X_pow_eq_monomial]
    · intro j _ hj; simp [hv_ne j hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hdvd_pow : g ∣ X ^ (i₀ : ℕ) := hcw ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hcop : IsCoprime g (X ^ (i₀ : ℕ)) :=
    IsCoprime.pow_right (n := (i₀ : ℕ)) (isCoprime_X_of_dvd_X_pow_sub_one hg)
  have hg1 : g ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd_pow)
  have hdeg0 := Polynomial.natDegree_le_of_dvd hg1 one_ne_zero
  rw [natDegree_one] at hdeg0
  omega

private lemma three_le_hammingMinDist_of_not_dvd {n dg gMask : ℕ} [NeZero n]
    (hn : n ≤ 18) (hg : polyOfMask gMask ∣ X ^ n - 1)
    (hdg : 1 ≤ dg) (hdg20 : dg < 20)
    (hlo : 2 ^ dg ≤ gMask) (hhi : gMask < 2 ^ (dg + 1))
    (hC : TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) ≠ ⊥)
    (hno2 : ∀ m ∈ Finset.Ico 1 n, gf2Mod dg gMask ((1 <<< m) + 1) ≠ 0) :
    3 ≤ (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) :
      Set (Fin n → ZMod 2)).hammingMinDist := by
  obtain ⟨_, hg_deg, _⟩ := polyOfMask_spec hdg20 hlo hhi
  set C₀ := TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask)
  have h2 : 2 ≤ (C₀ : Set (Fin n → ZMod 2)).hammingMinDist :=
    two_le_hammingMinDist_of_dvd_X_pow_sub_one hg (by omega) hC
  refine le_hammingMinDist_of_cyclicCode hC fun v hv hv0 ↦ ?_
  have hwt2 : 2 ≤ hammingNorm v :=
    h2.trans (Set.hammingMinDist_le_hammingNorm C₀.zero_mem hv hv0)
  by_contra hlt3
  have hwt_eq : hammingNorm v = 2 := by omega
  rw [hammingNorm, Finset.card_eq_two] at hwt_eq
  obtain ⟨i₁, i₂, hi12, hi12_eq⟩ := hwt_eq
  wlog hi_lt : (i₁ : ℕ) < (i₂ : ℕ) generalizing i₁ i₂
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with hlt | hgt
    · exact this i₁ i₂ hi12 hi12_eq hlt
    · exact this i₂ i₁ hi12.symm (hi12_eq.trans (Finset.pair_comm i₁ i₂)) hgt
  have hv_val : ∀ j : Fin n, j ∈ ({i₁, i₂} : Finset (Fin n)) → v j = 1 := fun j hj ↦ by
    rw [← hi12_eq] at hj
    exact (zmod2_eq_zero_or_one (v j)).resolve_left (Finset.mem_filter.mp hj).2
  have hv_zero : ∀ j : Fin n, j ∉ ({i₁, i₂} : Finset (Fin n)) → v j = 0 := fun j hj ↦ by
    rw [← hi12_eq] at hj
    by_contra hj0
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
  have hcw : TauCeti.codewordToPoly v = X ^ (i₁ : ℕ) + X ^ (i₂ : ℕ) := by
    change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = X ^ (i₁ : ℕ) + X ^ (i₂ : ℕ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ i ∈ ({i₁, i₂} : Finset (Fin n)))]
    have hzero_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ ({i₁, i₂} : Finset (Fin n))),
          Polynomial.monomial (i : ℕ) (v i)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hv_zero j (Finset.mem_filter.mp hj).2, map_zero]
    have hfilt_eq :
        Finset.univ.filter (fun i : Fin n ↦ i ∈ ({i₁, i₂} : Finset (Fin n))) = {i₁, i₂} := by
      ext j; simp
    rw [hzero_sum, add_zero, hfilt_eq, Finset.sum_pair hi12,
      hv_val i₁ (Finset.mem_insert_self i₁ {i₂}),
      hv_val i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)),
      X_pow_eq_monomial, X_pow_eq_monomial]
  set m := (i₂ : ℕ) - (i₁ : ℕ)
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hcw_fac : TauCeti.codewordToPoly v = X ^ (i₁ : ℕ) * (X ^ m - 1) := by
    rw [hcw, show (i₂ : ℕ) = (i₁ : ℕ) + m by omega, pow_add, sub_one_eq_add_one_zmod2 (X ^ m)]
    ring
  have hdvd_mul : polyOfMask gMask ∣ X ^ (i₁ : ℕ) * (X ^ m - 1) :=
    hcw_fac ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hdvd_Xm : polyOfMask gMask ∣ X ^ m - 1 :=
    (IsCoprime.pow_right (n := (i₁ : ℕ))
      (isCoprime_X_of_dvd_X_pow_sub_one hg)).dvd_of_dvd_mul_left hdvd_mul
  rw [X_pow_sub_one_eq_polyOfMask hm1 (by omega)] at hdvd_Xm
  have hr20 : (1 <<< m) + 1 < 2 ^ 20 := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h2m : 2 ^ m ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact hno2 m (Finset.mem_Ico.mpr ⟨hm1, hmn⟩) (gf2Mod_eq_zero_of_dvd hdg20 hlo hhi hr20 hdvd_Xm)

private lemma four_le_hammingMinDist_of_X_add_one_dvd {n : ℕ}
    {g : (ZMod 2)[X]} (hC : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (h3 : 3 ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → ZMod 2)).hammingMinDist)
    (heven : (X + 1 : (ZMod 2)[X]) ∣ g) :
    4 ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → ZMod 2)).hammingMinDist := by
  set C₀ := TauCeti.cyclicCodeOfGenPoly n g
  refine le_hammingMinDist_of_cyclicCode hC fun v hv hv0 ↦ ?_
  have hwt3 : 3 ≤ hammingNorm v :=
    h3.trans (Set.hammingMinDist_le_hammingNorm C₀.zero_mem hv hv0)
  have hX1_dvd : (X - C (1 : ZMod 2)) ∣ TauCeti.codewordToPoly v := by
    rw [C_1, sub_one_eq_add_one_zmod2 X]
    exact dvd_trans heven (TauCeti.mem_cyclicCodeOfGenPoly.mp hv)
  have hev0 : (TauCeti.codewordToPoly v).eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hX1_dvd
  rw [TauCeti.eval_codewordToPoly] at hev0
  have hsum_eq : (∑ i : Fin n, v i * (1 : ZMod 2) ^ (i : ℕ)) = (hammingNorm v : ZMod 2) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum_eq] at hev0
  have hdvd2 : 2 ∣ hammingNorm v := (ZMod.natCast_eq_zero_iff (hammingNorm v) 2).mp hev0
  omega

private lemma isBinaryCyclicCodeSpec_base {n k gMask cofMask : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ 18) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlo : 2 ^ (n - k) ≤ gMask) (hhi : gMask < 2 ^ (n - k + 1))
    (hcof_deg : gMask.log2 + cofMask.log2 ≤ 18)
    (hcof : gf2MulMask gMask cofMask = (1 <<< n) + 1) :
    let g := polyOfMask gMask
    let C₀ := TauCeti.cyclicCodeOfGenPoly n g
    NeZero n ∧ g.Monic ∧ g.natDegree = n - k ∧ g ∣ X ^ n - 1 ∧
      TauCeti.IsCyclicCode C₀ ∧ Module.finrank (ZMod 2) C₀ = k ∧ C₀ ≠ ⊥ := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hg_mon, hg_deg, _⟩ := polyOfMask_spec (by omega) hlo hhi
  have hg_dvd : polyOfMask gMask ∣ X ^ n - 1 :=
    ⟨polyOfMask cofMask, by
      rw [← polyOfMask_gf2MulMask_auto hcof_deg, hcof, X_pow_sub_one_eq_polyOfMask hn1 hn]⟩
  have hcyc : TauCeti.IsCyclicCode (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask)) :=
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hfin : Module.finrank (ZMod 2) (TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask)) = k := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd, hg_deg]
    omega
  have hC_ne : TauCeti.cyclicCodeOfGenPoly n (polyOfMask gMask) ≠ ⊥ := fun hbot ↦ by
    have h0 := hfin
    rw [hbot, finrank_bot] at h0
    omega
  exact ⟨inferInstance, hg_mon, hg_deg, hg_dvd, hcyc, hfin, hC_ne⟩

private lemma forall_Ico_no2_of_checkTree {n dg gMask : ℕ} (hn : n ≤ 18)
    (hcheck : checkTree 5 0
      (fun m ↦ (m == 0) || (n ≤ m) || (gf2Mod dg gMask ((1 <<< m) + 1) != 0)) = true) :
    ∀ m ∈ Finset.Ico 1 n, gf2Mod dg gMask ((1 <<< m) + 1) ≠ 0 := by
  intro m hm
  rw [Finset.mem_Ico] at hm
  have hm_tree := forall_Ico_of_checkTree 5 0 _ hcheck m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hm0 : (m == 0) = false := Bool.eq_false_iff.mpr fun h ↦ by simp [eq_of_beq h] at hm
  have hmn : decide (n ≤ m) = false := decide_eq_false (by omega)
  rw [hm0, hmn, Bool.false_or, Bool.false_or, bne_iff_ne] at hm_tree
  exact hm_tree

/-- Verifies `IsBinaryCyclicCodeSpec n k d gMask` for small-dimension binary cyclic codes (`k ≤ 9`)
by exhausting all nonzero message masks via `checkTree`. -/
theorem isBinaryCyclicCodeSpec_of_small_k (n k d gMask cofMask wQuotMask : ℕ)
    (hopt : IsOptimalBinaryLinearCode n k d)
    (harith : (1 ≤ n && n ≤ 18 && 1 ≤ k && k ≤ 9 && k ≤ n &&
      2 ^ (n - k) ≤ gMask && gMask < 2 ^ (n - k + 1) &&
      gMask.log2 + cofMask.log2 ≤ 18 &&
      gf2MulMask gMask cofMask == (1 <<< n) + 1 &&
      wQuotMask.log2 + gMask.log2 ≤ 18 &&
      gf2MulMask wQuotMask gMask < 2 ^ n &&
      0 < gf2MulMask wQuotMask gMask &&
      bitPopcount n (gf2MulMask wQuotMask gMask) == d &&
      checkTree k 0 (fun q ↦ (q == 0) || (d ≤ bitPopcount n (gf2MulMask q gMask)))) = true) :
    IsBinaryCyclicCodeSpec n k d gMask := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
  rcases harith with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn⟩, hk1⟩, hk⟩, hkn⟩, hlo⟩, hhi⟩, hcof_deg⟩, hcof⟩, hw_deg⟩, hw_lt⟩,
      hw_pos⟩, hw_wt⟩, hcheck⟩
  obtain ⟨_, hg_mon, _, hg_dvd, hcyc, hfin, hC_ne⟩ :=
    isBinaryCyclicCodeSpec_base hn1 hn hk1 hkn hlo hhi hcof_deg hcof
  have hc : ∀ q ∈ Finset.Ico 1 (2 ^ k), d ≤ bitPopcount n (gf2MulMask q gMask) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq_tree := forall_Ico_of_checkTree k 0 _ hcheck q
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hq0 : (q == 0) = false := Bool.eq_false_iff.mpr fun h ↦ by simp [eq_of_beq h] at hq
    rw [hq0, Bool.false_or, decide_eq_true_eq] at hq_tree
    exact hq_tree
  have hlb := le_hammingMinDist_of_small_k hn1 hn hk hkn hlo hhi hC_ne hc
  have hub := hammingMinDist_le_of_mask_witness hn1 hn hw_deg hw_lt hw_pos hw_wt
  exact ⟨hg_mon, hg_dvd, hcyc, hfin, le_antisymm hub hlb, hopt⟩

/-- Verifies `IsBinaryCyclicCodeSpec n k 2 gMask` for nontrivial binary cyclic codes with a
weight-2 codeword witness. -/
theorem isBinaryCyclicCodeSpec_of_d2 (n k gMask cofMask wQuotMask : ℕ)
    (hopt : IsOptimalBinaryLinearCode n k 2)
    (harith : (1 ≤ n && n ≤ 18 && 1 ≤ k && k < n &&
      2 ^ (n - k) ≤ gMask && gMask < 2 ^ (n - k + 1) &&
      gMask.log2 + cofMask.log2 ≤ 18 &&
      gf2MulMask gMask cofMask == (1 <<< n) + 1 &&
      wQuotMask.log2 + gMask.log2 ≤ 18 &&
      gf2MulMask wQuotMask gMask < 2 ^ n &&
      0 < gf2MulMask wQuotMask gMask &&
      bitPopcount n (gf2MulMask wQuotMask gMask) == 2) = true) :
    IsBinaryCyclicCodeSpec n k 2 gMask := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
  rcases harith with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn⟩, hk1⟩, hkn⟩, hlo⟩, hhi⟩, hcof_deg⟩, hcof⟩, hw_deg⟩, hw_lt⟩, hw_pos⟩,
      hw_wt⟩
  obtain ⟨_, hg_mon, hg_deg, hg_dvd, hcyc, hfin, hC_ne⟩ :=
    isBinaryCyclicCodeSpec_base hn1 hn hk1 (by omega) hlo hhi hcof_deg hcof
  have hlb := two_le_hammingMinDist_of_dvd_X_pow_sub_one hg_dvd (by rw [hg_deg]; omega) hC_ne
  have hub := hammingMinDist_le_of_mask_witness hn1 hn hw_deg hw_lt hw_pos hw_wt
  exact ⟨hg_mon, hg_dvd, hcyc, hfin, le_antisymm hub hlb, hopt⟩

/-- Verifies `IsBinaryCyclicCodeSpec n k 3 gMask` by ruling out weight-2 binomial multiples
`X ^ m + 1` (`1 ≤ m < n`) via `gf2Mod`. -/
theorem isBinaryCyclicCodeSpec_of_d3 (n k gMask cofMask wQuotMask : ℕ)
    (hopt : IsOptimalBinaryLinearCode n k 3)
    (harith : (1 ≤ n && n ≤ 18 && 1 ≤ k && k < n &&
      2 ^ (n - k) ≤ gMask && gMask < 2 ^ (n - k + 1) &&
      gMask.log2 + cofMask.log2 ≤ 18 &&
      gf2MulMask gMask cofMask == (1 <<< n) + 1 &&
      wQuotMask.log2 + gMask.log2 ≤ 18 &&
      gf2MulMask wQuotMask gMask < 2 ^ n &&
      0 < gf2MulMask wQuotMask gMask &&
      bitPopcount n (gf2MulMask wQuotMask gMask) == 3 &&
      checkTree 5 0
        (fun m ↦ (m == 0) || (n ≤ m) || (gf2Mod (n - k) gMask ((1 <<< m) + 1) != 0))) = true) :
    IsBinaryCyclicCodeSpec n k 3 gMask := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
  rcases harith with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn⟩, hk1⟩, hkn⟩, hlo⟩, hhi⟩, hcof_deg⟩, hcof⟩, hw_deg⟩, hw_lt⟩, hw_pos⟩,
      hw_wt⟩, hcheck⟩
  obtain ⟨_, hg_mon, _, hg_dvd, hcyc, hfin, hC_ne⟩ :=
    isBinaryCyclicCodeSpec_base hn1 hn hk1 (by omega) hlo hhi hcof_deg hcof
  have hlb := three_le_hammingMinDist_of_not_dvd hn hg_dvd (by omega) (by omega) hlo hhi hC_ne
    (forall_Ico_no2_of_checkTree hn hcheck)
  have hub := hammingMinDist_le_of_mask_witness hn1 hn hw_deg hw_lt hw_pos hw_wt
  exact ⟨hg_mon, hg_dvd, hcyc, hfin, le_antisymm hub hlb, hopt⟩

/-- Verifies `IsBinaryCyclicCodeSpec n k 4 gMask` for even-weight subcodes divisible by `X + 1`
that contain no weight-2 codewords. -/
theorem isBinaryCyclicCodeSpec_of_d4 (n k gMask cofMask wQuotMask evenQuotMask : ℕ)
    (hopt : IsOptimalBinaryLinearCode n k 4)
    (harith : (1 ≤ n && n ≤ 18 && 1 ≤ k && k < n &&
      2 ^ (n - k) ≤ gMask && gMask < 2 ^ (n - k + 1) &&
      gMask.log2 + cofMask.log2 ≤ 18 &&
      gf2MulMask gMask cofMask == (1 <<< n) + 1 &&
      wQuotMask.log2 + gMask.log2 ≤ 18 &&
      gf2MulMask wQuotMask gMask < 2 ^ n &&
      0 < gf2MulMask wQuotMask gMask &&
      bitPopcount n (gf2MulMask wQuotMask gMask) == 4 &&
      Nat.log2 3 + evenQuotMask.log2 ≤ 18 &&
      gf2MulMask 3 evenQuotMask == gMask &&
      checkTree 5 0
        (fun m ↦ (m == 0) || (n ≤ m) || (gf2Mod (n - k) gMask ((1 <<< m) + 1) != 0))) = true) :
    IsBinaryCyclicCodeSpec n k 4 gMask := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
  rcases harith with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn⟩, hk1⟩, hkn⟩, hlo⟩, hhi⟩, hcof_deg⟩, hcof⟩, hw_deg⟩, hw_lt⟩,
      hw_pos⟩, hw_wt⟩, heven_deg⟩, heven⟩, hcheck⟩
  obtain ⟨_, hg_mon, _, hg_dvd, hcyc, hfin, hC_ne⟩ :=
    isBinaryCyclicCodeSpec_base hn1 hn hk1 (by omega) hlo hhi hcof_deg hcof
  have h3 := three_le_hammingMinDist_of_not_dvd hn hg_dvd (by omega) (by omega) hlo hhi hC_ne
    (forall_Ico_no2_of_checkTree hn hcheck)
  have hX1_dvd : (X + 1 : (ZMod 2)[X]) ∣ polyOfMask gMask := by
    rw [← polyOfMask_three]
    exact ⟨polyOfMask evenQuotMask, by rw [← polyOfMask_gf2MulMask_auto heven_deg, heven]⟩
  have hlb := four_le_hammingMinDist_of_X_add_one_dvd hC_ne h3 hX1_dvd
  have hub := hammingMinDist_le_of_mask_witness hn1 hn hw_deg hw_lt hw_pos hw_wt
  exact ⟨hg_mon, hg_dvd, hcyc, hfin, le_antisymm hub hlb, hopt⟩

/-- Combines two verified binary cyclic code specifications with an explicit Bézout certificate for
`lcm(g₁, g₂)` to conclude `IsBinaryCyclicPair n k₁ d₁ k₂ d₂ ℓ g₁ g₂`. -/
theorem isBinaryCyclicPair_of_specs
    {n k₁ d₁ k₂ d₂ ℓ m₁ m₂ : ℕ} {g₁ g₂ : (ZMod 2)[X]}
    (hg₁_eq : g₁ = polyOfMask m₁) (hg₂_eq : g₂ = polyOfMask m₂)
    (hC₁ : IsBinaryCyclicCodeSpec n k₁ d₁ m₁)
    (hC₂ : IsBinaryCyclicCodeSpec n k₂ d₂ m₂)
    (gcdMask q₁ q₂ a b : ℕ)
    (harith : (1 ≤ n && n ≤ 18 && ℓ ≤ n && 0 < gcdMask && gcdMask < 2 ^ 20 &&
      gcdMask.log2 + q₁.log2 ≤ 18 && gcdMask.log2 + q₂.log2 ≤ 18 &&
      q₁.log2 + a.log2 ≤ 18 && q₂.log2 + b.log2 ≤ 18 &&
      m₁.log2 + q₂.log2 ≤ 18 &&
      gf2MulMask gcdMask q₁ == m₁ && gf2MulMask gcdMask q₂ == m₂ &&
      (gf2MulMask q₁ a ^^^ gf2MulMask q₂ b) == 1 &&
      2 ^ (n - ℓ) ≤ gf2MulMask m₁ q₂ && gf2MulMask m₁ q₂ < 2 ^ (n - ℓ + 1)) = true) :
    IsBinaryCyclicPair n k₁ d₁ k₂ d₂ ℓ g₁ g₂ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
  rcases harith with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn⟩, hℓ⟩, hgcd_pos⟩, hgcd_lt⟩, hd1⟩, hd2⟩, hb1⟩, hb2⟩, hlcm_deg⟩,
      hgcd1⟩, hgcd2⟩, hbez⟩, hlcm_lo⟩, hlcm_hi⟩
  have _ : NeZero n := ⟨by omega⟩
  subst hg₁_eq hg₂_eq
  rcases hC₁ with ⟨hg₁_mon, hg₁_dvd, hcyc₁, hfin₁, hd₁, hopt₁⟩
  rcases hC₂ with ⟨hg₂_mon, hg₂_dvd, hcyc₂, hfin₂, hd₂, hopt₂⟩
  refine ⟨hg₁_mon, hg₂_mon, hg₁_dvd, hg₂_dvd, hcyc₁, hcyc₂, hfin₁, hfin₂, hd₁, hd₂,
    hopt₁, hopt₂, ?_⟩
  rw [isLinearIntersectionPair_cyclicCodeOfGenPoly_iff hg₁_dvd hg₂_dvd hℓ]
  set G := polyOfMask gcdMask
  set Q₁ := polyOfMask q₁
  set Q₂ := polyOfMask q₂
  set A := polyOfMask a
  set B := polyOfMask b
  set L := polyOfMask (gf2MulMask m₁ q₂)
  have hG0 : G ≠ 0 := fun h0 ↦ by
    have heq := polyOfMask_inj_of_lt hgcd_lt (by decide) (h0.trans polyOfMask_zero.symm)
    omega
  have hm1_eq : polyOfMask m₁ = G * Q₁ := by rw [← hgcd1, polyOfMask_gf2MulMask_auto hd1]
  have hm2_eq : polyOfMask m₂ = G * Q₂ := by rw [← hgcd2, polyOfMask_gf2MulMask_auto hd2]
  have hL_eq : L = G * Q₁ * Q₂ := by
    dsimp [L]; rw [polyOfMask_gf2MulMask_auto hlcm_deg, hm1_eq]
  have hcop : IsCoprime Q₁ Q₂ := by
    refine ⟨A, B, ?_⟩
    have hmul : Q₁ * A + Q₂ * B = 1 := by
      rw [← polyOfMask_gf2MulMask_auto hb1, ← polyOfMask_gf2MulMask_auto hb2,
        ← polyOfMask_xor, hbez, ← polyOfMask_one]
    linear_combination hmul
  have hassoc : Associated (polyLcm (polyOfMask m₁) (polyOfMask m₂)) L := by
    rw [hm1_eq, hm2_eq, hL_eq]
    refine associated_of_dvd_dvd
      (polyLcm_dvd_iff.mpr ⟨dvd_mul_right _ _, ⟨Q₁, by ring⟩⟩) ?_
    obtain ⟨R, hR⟩ := dvd_polyLcm_left (G * Q₁) (G * Q₂)
    have hGQ2 : G * Q₂ ∣ G * (Q₁ * R) :=
      (dvd_polyLcm_right (G * Q₁) (G * Q₂)).trans (by rw [hR, mul_assoc])
    obtain ⟨T, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hG0).mp hGQ2)
    exact ⟨T, by rw [hR]; ring⟩
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)]
  exact (polyOfMask_spec (by omega) hlcm_lo hlcm_hi).2.1

end BinaryCodeSpecifications

end Papers.arxiv_2401_02077
