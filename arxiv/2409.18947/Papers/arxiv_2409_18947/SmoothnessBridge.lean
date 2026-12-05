module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.TwistedExteriorSmoothness
public import Papers.arxiv_2409_18947.ExteriorCalculus

/-!
# PBW-Basis Connectedness and Smoothness Bridge for Skew PBW Extensions

This module establishes PBW-basis connectedness for twisted derivations on skew PBW extensions over
characteristic-zero fields (`spbw_connected_of_poly`, `spbw_connected_of_mvPoly`) and derives the
differential-smoothness master theorems `IsSingleVarSkewPBW.isDifferentiallySmooth` and
`IsTwoVarSkewPBW.isDifferentiallySmooth` from compatible commuting automorphisms `ν_t` and `ν_{x_i}`
together with the Section 3–4 vanishing condition `q_{i,j}^{(s)} = 0` for `s ∉ {i, j}` (`i < j`).

## Main declarations

- `Papers.arxiv_2409_18947.spbw_connected_of_baseDeriv`,
  `Papers.arxiv_2409_18947.spbw_connected_of_vars`,
  `Papers.arxiv_2409_18947.spbw_connected_of_poly`,
  `Papers.arxiv_2409_18947.spbw_connected_of_mvPoly`.
- `Papers.arxiv_2409_18947.IsSingleVarSkewPBW.isDifferentiallySmooth`,
  `Papers.arxiv_2409_18947.IsTwoVarSkewPBW.isDifferentiallySmooth`.

## Source correspondence

- `arXiv:2409.18947v1` (`main.tex`):
  - Connectedness and smoothness reductions used in Theorems `smoothPBW2`, `smoothPBW3`,
    `smoothPBWn`, `smoothPBW22`, `smoothPBW23`, and `smoothPBW2n`.

## Formalization Notes

None (the `[CharZero k]` and `q_{i,j}^{(k)} = 0` (`k ∉ {i, j}`) requirements of the source are
documented in `Papers.arxiv_2409_18947.ErrataOneVar`,
`Papers.arxiv_2409_18947.ErrataHighDim`, and `Papers/arxiv_2409_18947/README.md`).
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus SkewPBW

section PBWConnectedness

private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma finsupp_sum_finset_sum_index {α β M κ : Type*} [AddCommMonoid β] [AddCommMonoid M]
    (s : Finset κ) (f : κ → α →₀ β) (g : α → β → M) (hg0 : ∀ a, g a 0 = 0)
    (hgadd : ∀ a b₁ b₂, g a (b₁ + b₂) = g a b₁ + g a b₂) :
    (∑ c ∈ s, f c).sum g = ∑ c ∈ s, (f c).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.sum_add_index' hg0 hgadd, ih]

private lemma twistedDeriv_one_eq_zero {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (ν : A →ₐ[k] A) (D : A →ₗ[k] A) (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b) :
    D 1 = 0 := by
  have h1 := hD 1 1
  rw [one_mul, map_one ν, mul_one, one_mul] at h1
  exact (add_left_cancel (by simpa using h1 : D 1 + 0 = D 1 + D 1)).symm

private lemma twistedDeriv_pow_eq_zero {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (ν : A →ₐ[k] A) (D : A →ₗ[k] A) (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b)
    {a : A} (ha : D a = 0) (m : ℕ) : D (a ^ m) = 0 := by
  induction m with
  | zero => rw [pow_zero]; exact twistedDeriv_one_eq_zero ν D hD
  | succ m ih => rw [pow_succ, hD, ih, ha, zero_mul, mul_zero, add_zero]

private lemma twistedDeriv_pow_self {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (ν : A →ₐ[k] A) (D : A →ₗ[k] A) (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b)
    {x : A} (hνx : ν x = x) (hDx : D x = 1) (m : ℕ) :
    D (x ^ m) = (m : k) • x ^ (m - 1) := by
  induction m with
  | zero =>
    rw [pow_zero, twistedDeriv_one_eq_zero ν D hD, Nat.cast_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, hD, ih, map_pow, hνx, hDx, mul_one]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, add_mul, smul_mul_assoc, ← pow_succ, Nat.cast_add,
        Nat.cast_one, add_smul, one_smul]

/-- For any skew PBW extension over `R`, a `ν`-twisted derivation `D` satisfying `ν (ι r) = ι r`,
`D (ι r) = ι (dR r)`, and `D (x i) = 0` acts coefficientwise by `dR` on `coords`. -/
theorem spbw_connected_of_baseDeriv {k R A : Type*} [CommRing k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A) (D : A →ₗ[k] A) (dR : R →ₗ[k] R)
    (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b)
    (hν_base : ∀ r : R, ν (ι r) = ι r) (hD_base : ∀ r : R, D (ι r) = ι (dR r))
    (hD_var : ∀ i : Fin n, D (x i) = 0) {a : A} (ha : D a = 0) (α : Fin n →₀ ℕ) :
    dR (h.coords a α) = 0 := by
  have hD_mon : ∀ β : Fin n →₀ ℕ, D (monomial x β) = 0 := fun β ↦ by
    rw [monomial_def]
    have hlist : ∀ l : List A, (∀ y ∈ l, D y = 0) → D l.prod = 0 := fun l hl ↦ by
      induction l with
      | nil => exact twistedDeriv_one_eq_zero ν D hD
      | cons y l ih =>
        rw [List.prod_cons, hD, hl y List.mem_cons_self,
          ih fun z hz ↦ hl z (List.mem_cons_of_mem y hz), zero_mul, mul_zero, add_zero]
    refine hlist _ fun y hy ↦ ?_
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
    exact twistedDeriv_pow_eq_zero ν D hD (hD_var i) (β i)
  have hDa : D a = ((h.coords a).mapRange dR (map_zero dR)).sum fun β r ↦
      ι.toRingHom r * monomial x β := by
    conv_lhs => rw [h.coords_spec a, Finsupp.sum, map_sum]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change D (ι (h.coords a β) * monomial x β) = ι (dR (h.coords a β)) * monomial x β
    rw [hD, hD_base, hν_base, hD_mon, mul_zero, add_zero]
  have hzero := h.coords_unique (ha ▸ hDa)
  have heq := congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f α) hzero
  simpa using heq

private lemma affine_pow_eq_sum {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (x : A) (u w : k) :
    ∀ m : ℕ, ∃ p : Fin (m + 1) → k,
      p (Fin.last m) = u ^ m ∧
      (u • x + algebraMap k A w) ^ m = ∑ d : Fin (m + 1), algebraMap k A (p d) * x ^ d.1
  | 0 => ⟨fun _ ↦ 1, by simp, by simp⟩
  | m + 1 => by
    obtain ⟨p, hlast, hpow⟩ := affine_pow_eq_sum x u w m
    let p' : Fin (m + 2) → k := fun d ↦
      (if h0 : d = 0 then 0 else u * p ⟨d.1 - 1, by omega⟩) +
        if hm : d.1 < m + 1 then w * p ⟨d.1, hm⟩ else 0
    refine ⟨p', ?_, ?_⟩
    · have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
      have hnlt : ¬ ((Fin.last (m + 1) : Fin (m + 2)).1 < m + 1) := by simp
      have hA : (if h0 : (Fin.last (m + 1) : Fin (m + 2)) = 0 then (0 : k) else
          u * p ⟨(Fin.last (m + 1) : Fin (m + 2)).1 - 1, by omega⟩) = u * p (Fin.last m) := by
        split_ifs with h0
        · exact absurd h0 hne
        · rfl
      have hB : (if hm : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then
          w * p ⟨(Fin.last (m + 1) : Fin (m + 2)).1, hm⟩ else (0 : k)) = 0 := by
        simp only [hnlt, ↓reduceDIte]
      dsimp only [p']
      rw [hA, hB, add_zero, hlast, ← pow_succ']
    · have hmul1 : (u • x) * ∑ d : Fin (m + 1), algebraMap k A (p d) * x ^ d.1 =
          ∑ d : Fin (m + 2),
            algebraMap k A (if h0 : d = 0 then 0 else u * p ⟨d.1 - 1, by omega⟩) * x ^ d.1 := by
        rw [Finset.mul_sum]
        have hstep : (∑ d : Fin (m + 1),
            (u • x) * (algebraMap k A (p d) * x ^ d.1)) =
            ∑ d : Fin (m + 1), algebraMap k A (u * p d) * x ^ d.succ.1 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Algebra.smul_def, mul_assoc, ← mul_assoc x, ← Algebra.commutes, mul_assoc,
            ← mul_assoc (algebraMap k A u), ← map_mul, ← pow_succ', Fin.val_succ]
        rw [hstep]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, ↓reduceDIte, map_zero, zero_mul, zero_add,
          Fin.succ_ne_zero, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      have hmul2 : algebraMap k A w * ∑ d : Fin (m + 1), algebraMap k A (p d) * x ^ d.1 =
          ∑ d : Fin (m + 2),
            algebraMap k A (if hm : d.1 < m + 1 then w * p ⟨d.1, hm⟩ else 0) * x ^ d.1 := by
        rw [Finset.mul_sum]
        have hstep : (∑ d : Fin (m + 1),
            algebraMap k A w * (algebraMap k A (p d) * x ^ d.1)) =
            ∑ d : Fin (m + 1), algebraMap k A (w * p d) * x ^ d.castSucc.1 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← mul_assoc, ← map_mul, Fin.val_castSucc]
        rw [hstep]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
          lt_self_iff_false, map_zero, zero_mul, add_zero]
      rw [pow_succ', hpow, add_mul, hmul1, hmul2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [p', map_add, add_mul]

private noncomputable def prodPow {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    (l : List (Fin n)) (γ : Fin n →₀ ℕ) : A :=
  (l.map fun i ↦ x i ^ γ i).prod

private lemma prodPow_finRange {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (γ : Fin n →₀ ℕ) :
    prodPow x (List.finRange n) γ = monomial x γ := by
  rw [prodPow, monomial_def, List.ofFn_eq_map]

private lemma prodPow_congr {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (l : List (Fin n))
    {γ γ' : Fin n →₀ ℕ} (h : ∀ j ∈ l, γ j = γ' j) : prodPow x l γ = prodPow x l γ' := by
  simp only [prodPow]
  congr 1
  exact List.map_congr_left fun j hj ↦ by rw [h j hj]

private lemma twistedDeriv_prodPow_eq_zero {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} {x : Fin n → A} (ν : A →ₐ[k] A) (D : A →ₗ[k] A)
    (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b) (s : Fin n)
    (hDx : ∀ i : Fin n, i ≠ s → D (x i) = 0) :
    ∀ (l : List (Fin n)) (γ : Fin n →₀ ℕ), (s ∉ l ∨ γ s = 0) → D (prodPow x l γ) = 0
  | [], γ, _ => by
    rw [prodPow, List.map_nil, List.prod_nil]
    exact twistedDeriv_one_eq_zero ν D hD
  | i :: l, γ, h => by
    rw [prodPow, List.map_cons, List.prod_cons, hD]
    have hi : D (x i ^ γ i) = 0 := by
      by_cases his : i = s
      · subst his
        have hgs : γ i = 0 := h.resolve_left (fun hm ↦ hm List.mem_cons_self)
        rw [hgs, pow_zero]
        exact twistedDeriv_one_eq_zero ν D hD
      · exact twistedDeriv_pow_eq_zero ν D hD (hDx i his) (γ i)
    have hl : D (prodPow x l γ) = 0 := by
      refine twistedDeriv_prodPow_eq_zero ν D hD s hDx l γ ?_
      rcases h with hmem | hgs
      · exact Or.inl fun hm ↦ hmem (List.mem_cons_of_mem i hm)
      · exact Or.inr hgs
    change D (x i ^ γ i) * prodPow x l γ + ν (x i ^ γ i) * D (prodPow x l γ) = 0
    rw [hi, hl, zero_mul, mul_zero, add_zero]

private lemma list_pairwise_not_mem {α : Type*} [Preorder α] {i : α} {l : List α}
    (hl : (i :: l).Pairwise (· < ·)) : i ∉ l := fun hm ↦
  lt_irrefl i ((List.pairwise_cons.mp hl).1 i hm)

private lemma twistedDeriv_prodPow_expand {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {n : ℕ} {x : Fin n → A} (ν : A →ₐ[k] A) (D : A →ₗ[k] A)
    (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b) (s : Fin n) (u : Fin n → kˣ)
    (w : Fin n → k)
    (hν_lt : ∀ i : Fin n, i < s → ν (x i) = (u i : k) • x i + algebraMap k A (w i))
    (hν_self : ν (x s) = x s) (hDx : ∀ i : Fin n, D (x i) = if i = s then 1 else 0) :
    ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      ∀ (γ : Fin n →₀ ℕ), s ∈ l → 0 < γ s → γ.support ⊆ l.toFinset →
        ∃ c : (Fin n →₀ ℕ) →₀ k,
          D (prodPow x l γ) = (c.sum fun β r ↦ algebraMap k A r * prodPow x l β) ∧
          (∀ β ∈ c.support, β.support ⊆ l.toFinset ∧
            ∀ j : Fin n, β j ≤ (γ - Finsupp.single s (1 : ℕ) : Fin n →₀ ℕ) j) ∧
          c (γ - Finsupp.single s 1) =
            (γ s : k) * ∏ j ∈ l.toFinset.filter (· < s), (u j : k) ^ γ j
  | [], _, γ, hmem, _, _ => absurd hmem List.not_mem_nil
  | i :: l, hl, γ, hmem, hgs, hsupp => by
    classical
    have hi_not : i ∉ l := list_pairwise_not_mem hl
    have hl_pair : l.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    have hl_lt : ∀ j ∈ l, i < j := (List.pairwise_cons.mp hl).1
    have hD_step : D (prodPow x (i :: l) γ) =
        D (x i ^ γ i) * prodPow x l γ + ν (x i ^ γ i) * D (prodPow x l γ) := by
      rw [prodPow, List.map_cons, List.prod_cons, hD]; rfl
    by_cases his : i = s
    · subst his
      have hs_not : i ∉ l := hi_not
      have hDl0 : D (prodPow x l γ) = 0 :=
        twistedDeriv_prodPow_eq_zero ν D hD i (fun j hj ↦ by simp [hDx j, hj]) l γ (Or.inl hs_not)
      have hDxi : D (x i ^ γ i) = (γ i : k) • x i ^ (γ i - 1) :=
        twistedDeriv_pow_self ν D hD hν_self (by simp [hDx i]) (γ i)
      let β₀ : Fin n →₀ ℕ := γ - Finsupp.single i 1
      have hβ₀_eq : x i ^ (γ i - 1) * prodPow x l γ = prodPow x (i :: l) β₀ := by
        conv_rhs => rw [prodPow, List.map_cons, List.prod_cons]
        have hβi : β₀ i = γ i - 1 := by simp [β₀]
        rw [hβi]
        congr 1
        refine prodPow_congr x l fun j hj ↦ ?_
        have hji : j ≠ i := fun heq ↦ hs_not (heq ▸ hj)
        simp [β₀, hji]
      refine ⟨Finsupp.single β₀ (γ i : k), ?_, ?_, ?_⟩
      · rw [hD_step, hDl0, mul_zero, add_zero, hDxi, smul_mul_assoc, Algebra.smul_def, hβ₀_eq,
          Finsupp.sum_single_index (by simp)]
      · intro β hβ
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hβ)
        refine ⟨fun j hj ↦ ?_, fun _ ↦ le_rfl⟩
        rw [Finsupp.mem_support_iff] at hj
        exact hsupp (Finsupp.mem_support_iff.mpr fun h0 ↦ hj (by simp [β₀, h0]))
      · have hemp : (i :: l).toFinset.filter (· < i) = ∅ := by
          ext j
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | hj)
          · exact lt_irrefl _
          · exact not_lt_of_gt (hl_lt j (List.mem_toFinset.mp hj))
        rw [hemp, Finset.prod_empty, mul_one, Finsupp.single_eq_same]
    · have hsl : s ∈ l := (List.mem_cons.mp hmem).resolve_left (Ne.symm his)
      have his_lt : i < s := hl_lt s hsl
      have hDxi : D (x i ^ γ i) = 0 :=
        twistedDeriv_pow_eq_zero ν D hD (by simp [hDx i, his]) (γ i)
      let γ' : Fin n →₀ ℕ := γ.erase i
      have hγ'_s : γ' s = γ s := Finsupp.erase_ne (Ne.symm his)
      have hγ'_eq : ∀ j ∈ l, γ' j = γ j := fun j hj ↦
        Finsupp.erase_ne (fun heq ↦ hi_not (heq ▸ hj))
      have hγ'_supp : γ'.support ⊆ l.toFinset := fun j hj ↦ by
        have hj' : j ≠ i ∧ γ j ≠ 0 := by simpa [γ'] using hj
        rcases List.mem_cons.mp
            (List.mem_toFinset.mp (hsupp (Finsupp.mem_support_iff.mpr hj'.2))) with
          rfl | hjl
        · exact absurd rfl hj'.1
        · exact List.mem_toFinset.mpr hjl
      obtain ⟨c', hc'_eq, hc'_supp, hc'_coeff⟩ :=
        twistedDeriv_prodPow_expand ν D hD s u w hν_lt hν_self hDx l hl_pair γ' hsl
          (hγ'_s ▸ hgs) hγ'_supp
      obtain ⟨p, hp_last, hp_eq⟩ := affine_pow_eq_sum (x i) (u i : k) (w i) (γ i)
      let c : (Fin n →₀ ℕ) →₀ k :=
        ∑ d : Fin (γ i + 1), p d • c'.mapDomain (· + Finsupp.single i d.1)
      have hinj : ∀ d : ℕ, Function.Injective (fun β : Fin n →₀ ℕ ↦ β + Finsupp.single i d) :=
        fun d ↦ add_left_injective (Finsupp.single i d)
      refine ⟨c, ?_, ?_, ?_⟩
      · have hprod_c : ∀ d : ℕ,
            (c'.mapDomain (· + Finsupp.single i d)).sum
              (fun β r ↦ algebraMap k A r * prodPow x (i :: l) β) =
            x i ^ d * (c'.sum fun β' r ↦ algebraMap k A r * prodPow x l β') := fun d ↦ by
          rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
              (fun _ _ _ ↦ by simp [map_add, add_mul]), Finsupp.mul_sum]
          refine Finset.sum_congr rfl fun β' hβ' ↦ ?_
          have hβ'i : β' i = 0 := Finsupp.notMem_support_iff.mp
            (fun hm ↦ hi_not (List.mem_toFinset.mp ((hc'_supp β' hβ').1 hm)))
          have hsub : prodPow x (i :: l) (β' + Finsupp.single i d) = x i ^ d * prodPow x l β' := by
            rw [prodPow, List.map_cons, List.prod_cons, Finsupp.add_apply, hβ'i, zero_add,
              Finsupp.single_eq_same]
            congr 1
            refine prodPow_congr x l fun j hj ↦ ?_
            have hji : j ≠ i := fun heq ↦ hi_not (heq ▸ hj)
            simp [hji]
          change algebraMap k A (c' β') * prodPow x (i :: l) (β' + Finsupp.single i d) =
            x i ^ d * (algebraMap k A (c' β') * prodPow x l β')
          rw [hsub, ← mul_assoc, Algebra.commutes, mul_assoc]
        have hsum_c : (c.sum fun β r ↦ algebraMap k A r * prodPow x (i :: l) β) =
            ∑ d : Fin (γ i + 1), (algebraMap k A (p d) * x i ^ d.1) *
              (c'.sum fun β' r ↦ algebraMap k A r * prodPow x l β') := by
          dsimp only [c]
          rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp)
            (fun _ _ _ ↦ by simp [map_add, add_mul])]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
          simp_rw [smul_eq_mul, map_mul, mul_assoc, ← Finsupp.mul_sum, hprod_c d.1]
        rw [hD_step, hDxi, zero_mul, zero_add, map_pow, hν_lt i his_lt, hp_eq,
          prodPow_congr x l (fun j hj ↦ (hγ'_eq j hj).symm), hc'_eq, Finset.sum_mul, hsum_c]
      · intro β hβ
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hβ
        obtain ⟨d, _, hdβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
        rw [Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hdβ
        have hmem_map : β ∈ (c'.mapDomain (· + Finsupp.single i d.1)).support :=
          Finsupp.mem_support_iff.mpr hdβ.2
        have hmem_sub := Finsupp.mapDomain_support hmem_map
        rw [Finset.mem_image] at hmem_sub
        obtain ⟨β', hβ', rfl⟩ := hmem_sub
        obtain ⟨hβ'_supp, hβ'_le⟩ := hc'_supp β' hβ'
        have hβ'i : β' i = 0 := Finsupp.notMem_support_iff.mp
          (fun hm ↦ hi_not (List.mem_toFinset.mp (hβ'_supp hm)))
        refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
        · rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hj
          by_cases hji : j = i
          · subst hji; simp
          · have hj' : β' j ≠ 0 := fun h0 ↦ hj (by simp [h0, hji])
            simpa [List.toFinset_cons] using
              Finset.mem_insert_of_mem (hβ'_supp (Finsupp.mem_support_iff.mpr hj'))
        · by_cases hji : j = i
          · subst hji
            rw [Finsupp.add_apply, hβ'i, zero_add, Finsupp.single_eq_same, Finsupp.tsub_apply]
            simp only [Finsupp.single_apply, Ne.symm his, ↓reduceIte, Nat.sub_zero]
            exact Nat.le_of_lt_succ d.2
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
            have hle' := hβ'_le j
            simpa [γ', hji] using hle'
      · let β₀ : Fin n →₀ ℕ := γ - Finsupp.single s 1
        have hterm : ∀ d : Fin (γ i + 1),
            (p d • c'.mapDomain (· + Finsupp.single i d.1)) β₀ =
              if d = Fin.last (γ i) then p d * c' (γ' - Finsupp.single s 1) else 0 := fun d ↦ by
          rw [Finsupp.smul_apply, smul_eq_mul]
          split_ifs with hd
          · have hβ₀_eq : (γ' - Finsupp.single s 1) + Finsupp.single i d.1 = β₀ := by
              ext j
              rw [hd, Fin.val_last]
              by_cases hji : j = i
              · subst hji; simp [γ', β₀, Ne.symm his]
              · by_cases hjs : j = s
                · subst hjs; simp [γ', β₀, Finsupp.erase_ne hji, hji]
                · simp [γ', β₀, hji, hjs]
            rw [← hβ₀_eq, Finsupp.mapDomain_apply_of_injective (hinj d.1)]
          · have h0 : c'.mapDomain (· + Finsupp.single i d.1) β₀ = 0 := by
              by_contra hnz
              have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
              rw [Finset.mem_image] at hmem
              obtain ⟨β', hβ', hβ'eq⟩ := hmem
              have hβ'i : β' i = 0 := Finsupp.notMem_support_iff.mp
                (fun hm ↦ hi_not (List.mem_toFinset.mp ((hc'_supp β' hβ').1 hm)))
              have hi_eq := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hβ'eq
              rw [Finsupp.add_apply, hβ'i, zero_add, Finsupp.single_eq_same] at hi_eq
              exact hd (Fin.ext (by simpa [β₀, Finsupp.tsub_apply, Ne.symm his] using hi_eq))
            rw [h0, mul_zero]
        dsimp only [c]
        rw [finsupp_finset_sum_apply, Finset.sum_congr rfl (fun d _ ↦ hterm d)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp_last, hc'_coeff, hγ'_s]
        have hfilt : (i :: l).toFinset.filter (· < s) =
            insert i (l.toFinset.filter (· < s)) := by
          ext j
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hjl, hjs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hjl, hjs⟩
          · rintro (rfl | ⟨hjl, hjs⟩)
            · exact ⟨Or.inl rfl, his_lt⟩
            · exact ⟨Or.inr hjl, hjs⟩
        have hin_filt : i ∉ l.toFinset.filter (· < s) := fun hm ↦
          hi_not (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
        rw [hfilt, Finset.prod_insert hin_filt]
        have hprod_eq : (∏ j ∈ l.toFinset.filter (· < s), (u j : k) ^ γ' j) =
            ∏ j ∈ l.toFinset.filter (· < s), (u j : k) ^ γ j :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [hγ'_eq j (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1)]
        rw [hprod_eq]
        ring

/-- Over a characteristic-zero field `k`, if an element `a = ∑ γ, (κ γ) • monomial x γ` lies in the
joint kernel of `D s` (`s : Fin n`) acting as coordinate derivatives, then `κ γ = 0` for all
`γ ≠ 0`, so `a = algebraMap k A (κ 0)`. -/
theorem spbw_connected_of_vars {k R A : Type*} [Field k] [CharZero k] [CommRing R] [Nontrivial R]
    [Algebra k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (ν : Fin n → (A →ₐ[k] A)) (D : Fin n → (A →ₗ[k] A))
    (u : Fin n → Fin n → kˣ) (w : Fin n → Fin n → k)
    (hD : ∀ (s : Fin n) (a b : A), D s (a * b) = D s a * b + ν s a * D s b)
    (hν_lt : ∀ s i : Fin n, i < s → ν s (x i) = (u s i : k) • x i + algebraMap k A (w s i))
    (hν_self : ∀ s : Fin n, ν s (x s) = x s)
    (hDx : ∀ s i : Fin n, D s (x i) = if i = s then 1 else 0)
    {κ : (Fin n →₀ ℕ) →₀ k} {a : A}
    (ha_eq : a = κ.sum fun γ c ↦ algebraMap k A c * monomial x γ)
    (hDa : ∀ s : Fin n, D s a = 0) :
    a = algebraMap k A (κ 0) := by
  classical
  have hκ0 : ∀ γ : Fin n →₀ ℕ, γ ≠ 0 → κ γ = 0 := by
    by_contra hne
    push Not at hne
    let S : Finset (Fin n →₀ ℕ) := κ.support.erase 0
    have hS : S.Nonempty := by
      obtain ⟨γ, hγ0, hκγ⟩ := hne
      exact ⟨γ, Finset.mem_erase.mpr ⟨hγ0, Finsupp.mem_support_iff.mpr hκγ⟩⟩
    obtain ⟨γ₀, hγ₀S, hγ₀_max⟩ := Finset.exists_max_image S Finsupp.degree hS
    have hγ₀_ne : γ₀ ≠ 0 := (Finset.mem_erase.mp hγ₀S).1
    have hγ₀_supp : γ₀ ∈ κ.support := (Finset.mem_erase.mp hγ₀S).2
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hγ₀_ne
    have hgs : 0 < γ₀ s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    let β₀ : Fin n →₀ ℕ := γ₀ - Finsupp.single s 1
    have hpair : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    have hD_mon : ∀ γ : Fin n →₀ ℕ, ∃ c : (Fin n →₀ ℕ) →₀ k,
        D s (monomial x γ) = (c.sum fun β r ↦ algebraMap k A r * monomial x β) ∧
        (∀ β ∈ c.support, ∀ j : Fin n, β j ≤ (γ - Finsupp.single s (1 : ℕ) : Fin n →₀ ℕ) j) ∧
        (γ s ≠ 0 → c (γ - Finsupp.single s 1) =
          (γ s : k) * ∏ j ∈ (List.finRange n).toFinset.filter (· < s), (u s j : k) ^ γ j) ∧
        (γ s = 0 → c = 0) := fun γ ↦ by
      by_cases h0 : γ s = 0
      · refine ⟨0, ?_, by simp, fun hne0 ↦ absurd h0 hne0, fun _ ↦ rfl⟩
        rw [Finsupp.sum_zero_index, ← prodPow_finRange]
        exact twistedDeriv_prodPow_eq_zero (ν s) (D s) (hD s) s
          (fun i his ↦ by simp [hDx s i, his]) (List.finRange n) γ (Or.inr h0)
      · obtain ⟨c, hc_eq, hc_supp, hc_coeff⟩ := twistedDeriv_prodPow_expand (ν s) (D s) (hD s)
          s (u s) (w s) (hν_lt s) (hν_self s) (hDx s) (List.finRange n) hpair γ
          (List.mem_finRange s) (Nat.pos_of_ne_zero h0) (fun j _ ↦ by simp)
        refine ⟨c, ?_, fun β hβ ↦ (hc_supp β hβ).2, fun _ ↦ hc_coeff, fun h0' ↦ absurd h0' h0⟩
        simpa only [prodPow_finRange] using hc_eq
    choose cs hcs_eq hcs_le hcs_pos hcs_zero using hD_mon
    have hDa_sum : D s a = ((∑ γ ∈ κ.support, κ γ • cs γ).sum fun β r ↦
        ι.toRingHom (algebraMap k R r) * monomial x β) := by
      conv_lhs => rw [ha_eq, Finsupp.sum]
      rw [map_sum, finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [map_add, add_mul])]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Algebra.smul_def, map_smul, hcs_eq γ, Finsupp.sum, Finset.smul_sum,
        Finsupp.sum_smul_index' (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change κ γ • (algebraMap k A (cs γ β) * monomial x β) =
        ι (algebraMap k R (κ γ * cs γ β)) * monomial x β
      rw [map_mul (algebraMap k R), map_mul ι, ι.commutes, ι.commutes, Algebra.smul_def,
        ← mul_assoc, ← Algebra.smul_def, Algebra.smul_def]
    have h0_eq : (0 : A) =
        ((∑ γ ∈ κ.support, κ γ • cs γ).mapRange (algebraMap k R) (map_zero _)).sum
          fun β r ↦ ι.toRingHom r * monomial x β := by
      rw [← hDa s, hDa_sum, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    have hzero := h.coords_unique h0_eq
    have hcoeff0_raw := congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f β₀) hzero
    rw [Finsupp.mapRange_apply, h.coords_zero, Finsupp.zero_apply] at hcoeff0_raw
    have hcoeff0 : ∑ γ ∈ κ.support, (κ γ • cs γ) β₀ = 0 := by
      rw [← finsupp_finset_sum_apply]
      exact (FaithfulSMul.algebraMap_injective k R) (by simpa using hcoeff0_raw)
    have hterm : ∀ γ ∈ κ.support,
        ((κ γ • cs γ) β₀) = if γ = γ₀ then κ γ₀ * cs γ₀ β₀ else 0 := fun γ hγ ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul]
      split_ifs with hgg
      · subst hgg; rfl
      · by_cases hmem : β₀ ∈ (cs γ).support
        · have hne0 : γ ≠ 0 := fun h0 ↦ by
            rw [h0, hcs_zero 0 (by simp)] at hmem; simp at hmem
          have hγs_ne : γ s ≠ 0 := fun h0 ↦ by
            rw [hcs_zero γ h0] at hmem; simp at hmem
          have hle_j : ∀ j : Fin n, γ₀ j ≤ γ j := fun j ↦ by
            have hle := hcs_le γ β₀ hmem j
            by_cases hjs : j = s
            · subst hjs; simp only [β₀, Finsupp.tsub_apply, Finsupp.single_eq_same] at hle; omega
            · simpa [β₀, hjs] using hle
          have hdeg_eq : ∀ d : Fin n →₀ ℕ, d.degree = ∑ j : Fin n, d j := fun d ↦ by
            simp only [Finsupp.degree_apply]
            exact Finset.sum_subset (Finset.subset_univ d.support)
              (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj)
          have hdeg_le : γ₀.degree ≤ γ.degree := by
            rw [hdeg_eq, hdeg_eq]
            exact Finset.sum_le_sum (fun j _ ↦ hle_j j)
          have hdeg_ge : γ.degree ≤ γ₀.degree := hγ₀_max γ (Finset.mem_erase.mpr ⟨hne0, hγ⟩)
          have hsum_eq : ∑ j : Fin n, γ₀ j = ∑ j : Fin n, γ j := by
            rw [← hdeg_eq γ₀, ← hdeg_eq γ]
            exact le_antisymm hdeg_le hdeg_ge
          have hEq : γ₀ = γ := Finsupp.ext fun j ↦ by
            by_contra hjne
            have hlt_j : γ₀ j < γ j := lt_of_le_of_ne (hle_j j) hjne
            have hlt_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), γ₀ i <
                ∑ i ∈ (Finset.univ : Finset (Fin n)), γ i :=
              Finset.sum_lt_sum (fun i _ ↦ hle_j i) ⟨j, Finset.mem_univ j, hlt_j⟩
            exact hlt_sum.ne hsum_eq
          exact absurd hEq.symm hgg
        · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    rw [Finset.sum_congr rfl hterm] at hcoeff0
    simp only [Finset.sum_ite_eq', hγ₀_supp, ↓reduceIte] at hcoeff0
    rcases mul_eq_zero.mp hcoeff0 with hκ | hfac
    · exact Finsupp.mem_support_iff.mp hγ₀_supp hκ
    · rw [show β₀ = γ₀ - Finsupp.single s 1 from rfl, hcs_pos γ₀ hgs.ne'] at hfac
      rcases mul_eq_zero.mp hfac with hcast | hprod
      · exact (Nat.cast_ne_zero.mpr hgs.ne') hcast
      · obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
        exact pow_ne_zero (γ₀ j) (u s j).ne_zero hj0
  calc a = κ.sum fun γ c ↦ algebraMap k A c * monomial x γ := ha_eq
    _ = algebraMap k A (κ 0) * monomial x 0 :=
        Finsupp.sum_eq_single 0 (fun γ _ hγ ↦ by simp [hκ0 γ hγ]) (by simp)
    _ = algebraMap k A (κ 0) := by simp

/-- Connectedness of a twisted multi-derivation on a skew PBW extension over
`Polynomial k` over a characteristic-zero field `k`. -/
theorem spbw_connected_of_poly {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (νt : A →ₐ[k] A) (dt : A →ₗ[k] A)
    (hdt : ∀ a b : A, dt (a * b) = dt a * b + νt a * dt b)
    (hνt_base : ∀ r : Polynomial k, νt (ι r) = ι r)
    (hdt_base : ∀ r : Polynomial k, dt (ι r) = ι (Polynomial.derivative r))
    (hdt_var : ∀ i : Fin n, dt (x i) = 0)
    (ν : Fin n → (A →ₐ[k] A)) (D : Fin n → (A →ₗ[k] A))
    (u : Fin n → Fin n → kˣ) (w : Fin n → Fin n → k)
    (hD : ∀ (s : Fin n) (a b : A), D s (a * b) = D s a * b + ν s a * D s b)
    (hν_lt : ∀ s i : Fin n, i < s → ν s (x i) = (u s i : k) • x i + algebraMap k A (w s i))
    (hν_self : ∀ s : Fin n, ν s (x s) = x s)
    (hDx : ∀ s i : Fin n, D s (x i) = if i = s then 1 else 0)
    {a : A} (hdt_a : dt a = 0) (hDa : ∀ s : Fin n, D s a = 0) :
    a ∈ Set.range (algebraMap k A) := by
  have hconst : ∀ α : Fin n →₀ ℕ, ∃ c : k, h.coords a α = Polynomial.C c := fun α ↦ by
    have hd0 := spbw_connected_of_baseDeriv h νt dt Polynomial.derivative hdt
      hνt_base hdt_base hdt_var hdt_a α
    exact ⟨(h.coords a α).coeff 0, Polynomial.eq_C_of_derivative_eq_zero hd0⟩
  let κ : (Fin n →₀ ℕ) →₀ k :=
    (h.coords a).mapRange (fun r : Polynomial k ↦ r.coeff 0) (Polynomial.coeff_zero 0)
  have ha_eq : a = κ.sum fun γ c ↦ algebraMap k A c * monomial x γ := by
    conv_lhs => rw [h.coords_spec a]
    conv_rhs =>
      dsimp only [κ]
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp only [map_zero, zero_mul])]
    refine Finsupp.sum_congr fun α _ ↦ ?_
    obtain ⟨c, hc⟩ := hconst α
    change ι (h.coords a α) * monomial x α =
      algebraMap k A ((h.coords a α).coeff 0) * monomial x α
    rw [hc, Polynomial.coeff_C_zero, ← Polynomial.algebraMap_eq, ι.commutes]
  exact ⟨κ 0, (spbw_connected_of_vars h ν D u w hD hν_lt hν_self hDx ha_eq hDa).symm⟩

/-- Connectedness of a twisted multi-derivation on a skew PBW extension over
`MvPolynomial (Fin 2) k` over a characteristic-zero field `k`. -/
theorem spbw_connected_of_mvPoly {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (νt : Fin 2 → (A →ₐ[k] A)) (dt : Fin 2 → (A →ₗ[k] A))
    (hdt : ∀ (l : Fin 2) (a b : A), dt l (a * b) = dt l a * b + νt l a * dt l b)
    (hνt_base : ∀ (l : Fin 2) (r : MvPolynomial (Fin 2) k), νt l (ι r) = ι r)
    (hdt_base : ∀ (l : Fin 2) (r : MvPolynomial (Fin 2) k),
      dt l (ι r) = ι (MvPolynomial.pderiv l r))
    (hdt_var : ∀ (l : Fin 2) (i : Fin n), dt l (x i) = 0)
    (ν : Fin n → (A →ₐ[k] A)) (D : Fin n → (A →ₗ[k] A))
    (u : Fin n → Fin n → kˣ) (w : Fin n → Fin n → k)
    (hD : ∀ (s : Fin n) (a b : A), D s (a * b) = D s a * b + ν s a * D s b)
    (hν_lt : ∀ s i : Fin n, i < s → ν s (x i) = (u s i : k) • x i + algebraMap k A (w s i))
    (hν_self : ∀ s : Fin n, ν s (x s) = x s)
    (hDx : ∀ s i : Fin n, D s (x i) = if i = s then 1 else 0)
    {a : A} (hdt_a : ∀ l : Fin 2, dt l a = 0) (hDa : ∀ s : Fin n, D s a = 0) :
    a ∈ Set.range (algebraMap k A) := by
  have hconst : ∀ α : Fin n →₀ ℕ, ∃ c : k, h.coords a α = MvPolynomial.C c := fun α ↦ by
    have hd0 : ∀ l : Fin 2, MvPolynomial.pderiv l (h.coords a α) = 0 := fun l ↦
      spbw_connected_of_baseDeriv h (νt l) (dt l) (MvPolynomial.pderiv l).toLinearMap (hdt l)
        (hνt_base l) (hdt_base l) (hdt_var l) (hdt_a l) α
    refine ⟨(h.coords a α).coeff 0, ?_⟩
    ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs; rfl
    · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hs)
      have hls : 1 ≤ s l := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl))
      let s' : Fin 2 →₀ ℕ := s - Finsupp.single l 1
      have hs_eq : s' + Finsupp.single l 1 = s := by
        ext j; by_cases hj : j = l <;> simp [s', hj, hls]
      have hpd := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff s') (hd0 l)
      rw [MvPolynomial.coeff_pderiv, hs_eq, AddMonoidAlgebra.coeff_zero] at hpd
      have hnz : ((s' l : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s' l)
      exact (mul_eq_zero.mp hpd).resolve_right hnz
  let κ : (Fin n →₀ ℕ) →₀ k := (h.coords a).mapRange (MvPolynomial.eval (0 : Fin 2 → k))
    (map_zero (MvPolynomial.eval 0))
  have ha_eq : a = κ.sum fun γ c ↦ algebraMap k A c * monomial x γ := by
    conv_lhs => rw [h.coords_spec a]
    conv_rhs =>
      dsimp only [κ]
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp only [map_zero, zero_mul])]
    refine Finsupp.sum_congr fun α _ ↦ ?_
    obtain ⟨c, hc⟩ := hconst α
    change ι (h.coords a α) * monomial x α =
      algebraMap k A (MvPolynomial.eval 0 (h.coords a α)) * monomial x α
    rw [hc, MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, ι.commutes]
  exact ⟨κ 0, (spbw_connected_of_vars h ν D u w hD hν_lt hν_self hDx ha_eq hDa).symm⟩

end PBWConnectedness

section SmoothnessBridge

private lemma poly_deriv_affineEquiv_symm {k : Type*} [CommRing k] (a : kˣ) (b : k)
    (r : Polynomial k) :
    Polynomial.derivative ((polyAffineEquiv a b).symm r) =
      ((a⁻¹ : kˣ) : k) • (polyAffineEquiv a b).symm (Polynomial.derivative r) := by
  have hsym_eq : (polyAffineEquiv a b).symm.toAlgHom =
      polyAffineEndo ((a⁻¹ : kˣ) : k) (-((a⁻¹ : kˣ) : k) * b) :=
    Polynomial.algHom_ext (by simp [sub_eq_add_neg, mul_add, neg_mul])
  have hsym : ∀ g : Polynomial k, (polyAffineEquiv a b).symm g =
      g.comp (Polynomial.C ((a⁻¹ : kˣ) : k) * Polynomial.X +
        Polynomial.C (-((a⁻¹ : kˣ) : k) * b)) := fun g ↦ by
    change (polyAffineEquiv a b).symm.toAlgHom g = _; rw [hsym_eq, polyAffineEndo_apply]
  have hder : Polynomial.derivative (Polynomial.C ((a⁻¹ : kˣ) : k) * Polynomial.X +
      Polynomial.C (-((a⁻¹ : kˣ) : k) * b)) = Polynomial.C ((a⁻¹ : kˣ) : k) := by
    simp [Polynomial.derivative_add, Polynomial.derivative_mul]
  rw [hsym r, Polynomial.derivative_comp, hsym (Polynomial.derivative r), hder,
    ← Polynomial.smul_eq_C_mul]

private lemma mv2_pderiv_diagAffineEquiv_symm {k : Type*} [CommRing k] (a0 : kˣ) (b0 : k)
    (a1 : kˣ) (b1 : k) (l : Fin 2) (r : MvPolynomial (Fin 2) k) :
    MvPolynomial.pderiv l ((mv2DiagAffineEquiv a0 b0 a1 b1).symm r) =
      ((if l = 0 then (a0⁻¹ : kˣ) else (a1⁻¹ : kˣ) : kˣ) : k) •
        (mv2DiagAffineEquiv a0 b0 a1 b1).symm (MvPolynomial.pderiv l r) := by
  let φ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k := mv2DiagAffineEquiv a0 b0 a1 b1
  have hchain : ∀ p : MvPolynomial (Fin 2) k,
      MvPolynomial.pderiv l (φ.symm p) =
        ∑ m : Fin 2, (φ.symm (MvPolynomial.pderiv m p)) *
          MvPolynomial.pderiv l (φ.symm (MvPolynomial.X m)) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
        MvPolynomial.pderiv_C]
      simp
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p j hp =>
      have hpj : MvPolynomial.pderiv j (p * MvPolynomial.X j) =
          MvPolynomial.pderiv j p * MvPolynomial.X j + p := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
      rw [map_mul, MvPolynomial.pderiv_mul, hp, Finset.sum_mul]
      have hterm : ∀ m : Fin 2,
          (φ.symm (MvPolynomial.pderiv m (p * MvPolynomial.X j))) *
              MvPolynomial.pderiv l (φ.symm (MvPolynomial.X m)) =
            (φ.symm (MvPolynomial.pderiv m p) * MvPolynomial.pderiv l (φ.symm (MvPolynomial.X m))) *
                φ.symm (MvPolynomial.X j) +
              if m = j then φ.symm p * MvPolynomial.pderiv l (φ.symm (MvPolynomial.X j)) else 0 :=
        fun m ↦ by
          split_ifs with hmj
          · subst hmj
            rw [hpj, map_add, map_mul]
            ring
          · rw [add_zero, MvPolynomial.pderiv_mul,
              MvPolynomial.pderiv_X_of_ne (Ne.symm hmj), mul_zero, add_zero, map_mul]
            ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hchain r]
  induction l using Fin.cases with
  | zero =>
    simp only [↓reduceIte]
    rw [Fin.sum_univ_two]
    have h0 : MvPolynomial.pderiv (0 : Fin 2) (φ.symm (MvPolynomial.X 0)) =
        MvPolynomial.C ((a0⁻¹ : kˣ) : k) := by
      dsimp only [φ]
      rw [mv2DiagAffineEquiv_symm_X_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_sub, MvPolynomial.pderiv_C, sub_zero, MvPolynomial.pderiv_X_self,
        mul_one]
    have h1 : MvPolynomial.pderiv (0 : Fin 2) (φ.symm (MvPolynomial.X 1)) = 0 := by
      dsimp only [φ]
      rw [mv2DiagAffineEquiv_symm_X_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_sub, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
    rw [h0, h1]
    simp [mul_comm, MvPolynomial.smul_eq_C_mul, φ]
  | succ l =>
    obtain rfl : l = 0 := Subsingleton.elim l 0
    rw [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [Fin.sum_univ_two]
    have h0 : MvPolynomial.pderiv (1 : Fin 2) (φ.symm (MvPolynomial.X 0)) = 0 := by
      dsimp only [φ]
      rw [mv2DiagAffineEquiv_symm_X_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_sub, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
    have h1 : MvPolynomial.pderiv (1 : Fin 2) (φ.symm (MvPolynomial.X 1)) =
        MvPolynomial.C ((a1⁻¹ : kˣ) : k) := by
      dsimp only [φ]
      rw [mv2DiagAffineEquiv_symm_X_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_sub, MvPolynomial.pderiv_C, sub_zero, MvPolynomial.pderiv_X_self,
        mul_one]
    rw [h0, h1]
    simp [mul_comm, MvPolynomial.smul_eq_C_mul, φ]

/-- Differential smoothness master theorem for single-variable skew PBW extensions
`IsSingleVarSkewPBW h a b p c q0 qk` over a characteristic-zero field `k`. -/
theorem IsSingleVarSkewPBW.isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (νt : A ≃ₐ[k] A) (hνt_C : ∀ f : Polynomial k, νt (ι f) = ι f)
    (hνt_x : ∀ i : Fin n, νt (x i) = (a i : k) • x i + ι (Polynomial.derivative (p i)))
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : Polynomial k),
      νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j →
      νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s))
    (hcomm_tx : ∀ s : Fin n, ∀ y : A, νt (νx s y) = νx s (νt y))
    (hcomm_xx : ∀ r s : Fin n, ∀ y : A, νx r (νx s y) = νx s (νx r y))
    (hqk_zero : ∀ i j s : Fin n, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A := by
  have : Nontrivial A := ⟨⟨ι 1, ι 0, fun e ↦ one_ne_zero (h.injective (by simpa using e))⟩⟩
  have hCi : ∀ t : k, ι (Polynomial.C t) = algebraMap k A t := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hνt_C' : ∀ f : Polynomial k, νt.toAlgHom (ι f) = ι f := hνt_C
  have hνt_x' : ∀ i : Fin n,
      νt.toAlgHom (x i) = (a i : k) • x i + ι (Polynomial.derivative (p i)) := hνt_x
  have hνx_C' : ∀ (s : Fin n) (f : Polynomial k),
      (νx s).toAlgHom (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f) := hνx_C
  have hνx_self' : ∀ s : Fin n, (νx s).toAlgHom (x s) = x s := hνx_self
  have hνx_lt' : ∀ s j : Fin n, s < j →
      (νx s).toAlgHom (x j) = (c s j : k) • x j + algebraMap k A (qk s j s) := hνx_lt
  have hνx_gt' : ∀ s i : Fin n, i < s →
      (νx s).toAlgHom (x i) =
        ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s) := hνx_gt
  let dt : A →ₗ[k] A := singleVarTwistedDeriv hs νt.toAlgHom
    (ι.toLinearMap.comp Polynomial.derivative) (by simp)
    (fun r s ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.derivative_mul,
        map_add, map_mul, hνt_C'])
    (fun _ ↦ 0)
    (fun i ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.derivative_X,
        map_one, mul_one, mul_zero, zero_mul, add_zero, one_mul, smul_zero, zero_add]
      exact hνt_x' i)
    (fun i j _ ↦ by simp)
  let dx : Fin n → (A →ₗ[k] A) := fun s ↦ singleVarTwistedDeriv hs (νx s).toAlgHom
    0 rfl (fun _ _ ↦ by simp) (fun i ↦ if i = s then 1 else 0)
    (fun i ↦ by
      by_cases his : i = s
      · subst his
        simp only [LinearMap.zero_apply, ↓reduceIte, hνx_C', polyAffineEquiv_symm_X, map_mul,
          map_sub, hCi, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
          Algebra.smul_def]
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
          one_mul, sub_add_cancel]
      · simp [his])
    (fun i j hij ↦ by
      by_cases hsi : s = i
      · subst hsi
        have hsj : j ≠ s := hij.ne'
        simp only [↓reduceIte, hsj, hνx_lt' s j hij]
        rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
        simp [Algebra.algebraMap_eq_smul_one]
      · by_cases hsj : s = j
        · subst hsj
          simp only [↓reduceIte, Ne.symm hsi, hνx_gt' s i hij, mul_zero, zero_mul, one_mul,
            zero_add, add_zero, Units.smul_def, Algebra.smul_def]
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
          have hcinv : (c i s : k) * ((c i s)⁻¹ : kˣ) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          simp only [↓reduceIte, mul_one]
          rw [mul_add, ← mul_assoc, ← map_mul, hcinv, map_one, one_mul, ← map_mul,
            ← mul_assoc, mul_neg, hcinv, neg_one_mul, map_neg, add_assoc, neg_add_cancel, add_zero]
        · have hs0 : qk i j s = 0 := hqk_zero i j s hij hsi hsj
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
          simp [Ne.symm hsi, Ne.symm hsj, hs0])
  have hdt_leib : ∀ u v : A, dt (u * v) = dt u * v + νt u * dt v :=
    singleVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdx_leib : ∀ (s : Fin n) (u v : A), dx s (u * v) = dx s u * v + νx s u * dx s v :=
    fun s ↦ singleVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  let lam : Fin (n + 1) → Fin (n + 1) → kˣ := Fin.cases
    (Fin.cases 1 a) (fun i ↦ Fin.cases (a i)⁻¹ (fun j ↦ c i j))
  have hlam_0s : ∀ s : Fin n, lam 0 s.succ = a s := fun s ↦ rfl
  have hlam_ss : ∀ i j : Fin n, lam i.succ j.succ = c i j := fun i j ↦ rfl
  have hdx_νt : ∀ (s : Fin n) (y : A), dx s (νt y) = (a s : k) • νt (dx s y) := fun s ↦
    spbw_twistedDeriv_intertwine h (νx s).toAlgHom νt.toAlgHom (dx s) (a s : k)
      (fun y ↦ (hcomm_tx s y).symm) (hdx_leib s)
      (fun r ↦ by simp [dx, hνt_C'])
      (fun i ↦ by
        rw [hνt_x' i, map_add, map_smul]
        simp only [dx, singleVarTwistedDeriv_var, singleVarTwistedDeriv_ι, LinearMap.zero_apply,
          add_zero]
        by_cases his : i = s
        · subst his; simp
        · simp [his])
  have hdt_νx : ∀ (s : Fin n) (y : A), dt (νx s y) = (((a s)⁻¹ : kˣ) : k) • νx s (dt y) :=
    fun s ↦
      spbw_twistedDeriv_intertwine h νt.toAlgHom (νx s).toAlgHom dt (((a s)⁻¹ : kˣ) : k)
        (fun y ↦ hcomm_tx s y) hdt_leib
        (fun r ↦ by
          rw [hνx_C' s r]
          simp only [dt, singleVarTwistedDeriv_ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
          rw [poly_deriv_affineEquiv_symm, map_smul, hνx_C' s])
        (fun i ↦ by
          have hdt_x : dt (x i) = 0 := by simp [dt]
          rw [hdt_x, map_zero, smul_zero]
          have h1 : dt (1 : A) = 0 := twistedDeriv_one_eq_zero νt.toAlgHom dt hdt_leib
          rcases lt_trichotomy i s with his | his | hsi
          · rw [hνx_gt' s i his, Units.smul_def, map_add, map_smul, hdt_x, smul_zero, zero_add,
              Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
          · rw [his, hνx_self' s, ← his, hdt_x]
          · rw [hνx_lt' s i hsi, map_add, map_smul, hdt_x, smul_zero, zero_add,
              Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero])
  have hdx_νx : ∀ {r s : Fin n}, r ≠ s → ∀ y : A,
      dx s (νx r y) = (skewQ lam r.succ s.succ : k) • νx r (dx s y) := fun {r s} hrs ↦
    spbw_twistedDeriv_intertwine h (νx s).toAlgHom (νx r).toAlgHom (dx s)
      (skewQ lam r.succ s.succ : k) (fun y ↦ hcomm_xx s r y) (hdx_leib s)
      (fun r' ↦ by simp [dx, hνx_C' r r'])
      (fun i ↦ by
        have h1 : dx s (1 : A) = 0 := twistedDeriv_one_eq_zero (νx s).toAlgHom (dx s) (hdx_leib s)
        have hxi : ∀ j : Fin n, dx s (x j) = if j = s then 1 else 0 := fun j ↦ by simp [dx]
        have hcon : ∀ (u₀ w₀ : k) (j : Fin n),
            dx s (u₀ • x j + algebraMap k A w₀) = if j = s then u₀ • 1 else 0 := fun u₀ w₀ j ↦ by
          rw [map_add, map_smul, hxi j, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
            add_zero]
          by_cases hjs : j = s <;> simp [hjs]
        rcases lt_trichotomy i r with hir | hir | hri
        · rw [hνx_gt' r i hir, Units.smul_def, hcon, hxi i]
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, map_one, skewQ_gt _ (Fin.succ_lt_succ_iff.mpr hir), hlam_ss]
          · simp [his]
        · rw [hir, hνx_self' r, ← hir, hxi i]
          have his : i ≠ s := fun h0 ↦ hrs (hir.symm.trans h0)
          simp only [his, ↓reduceIte, map_zero, smul_zero]
        · rw [hνx_lt' r i hri, hcon, hxi i]
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, map_one, skewQ_lt _ (Fin.succ_lt_succ_iff.mpr hri), hlam_ss]
          · simp [his])
  let data : TwistedMultiDerivation k A (n + 1) :=
    { ν := Fin.cases νt νx
      partialDeriv := Fin.cases dt dx
      lam := lam
      ν_comm := fun i j y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ s => exact hcomm_tx s y
        | succ r =>
          induction j using Fin.cases with
          | zero => exact (hcomm_tx r y).symm
          | succ s => exact hcomm_xx r s y
      partialDeriv_leibniz := fun i u v ↦ by
        induction i using Fin.cases with
        | zero => exact hdt_leib u v
        | succ s => exact hdx_leib s u v
      partialDeriv_ν := fun {i j} hij y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ s =>
            rw [skewQ_lt _ (Fin.succ_pos s), hlam_0s]
            exact hdx_νt s y
        | succ r =>
          induction j using Fin.cases with
          | zero =>
            rw [skewQ_gt _ (Fin.succ_pos r), hlam_0s]
            exact hdt_νx r y
          | succ s =>
            exact hdx_νx (fun hre ↦ hij (congrArg Fin.succ hre)) y
      partialDeriv_comm := fun {i j} hij y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ s =>
            refine spbw_twistedDeriv_comm h (νx s).toAlgHom νt.toAlgHom (dx s) dt (a s : k)
              (((a s)⁻¹ : kˣ) : k) (by simp) (fun z ↦ (hcomm_tx s z).symm) (hdx_leib s) hdt_leib
              (hdx_νt s) (hdt_νx s) (fun r ↦ by simp [dt, dx])
              (fun l ↦ by
                have hdt_l : dt (x l) = 0 := by simp [dt]
                have hdx_l : dx s (x l) = if l = s then 1 else 0 := by simp [dx]
                rw [hdt_l, hdx_l, map_zero]
                split_ifs <;> simp [twistedDeriv_one_eq_zero νt.toAlgHom dt hdt_leib]) y
        | succ r =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Fin.zero_le _).not_gt
          | succ s =>
            have hrs : r < s := Fin.succ_lt_succ_iff.mp hij
            refine spbw_twistedDeriv_comm h (νx s).toAlgHom (νx r).toAlgHom (dx s) (dx r)
              (c r s : k) (((c r s)⁻¹ : kˣ) : k) (by simp) (fun z ↦ hcomm_xx s r z)
              (hdx_leib s) (hdx_leib r)
              (by simpa [skewQ_lt _ hij, hlam_ss] using hdx_νx hrs.ne)
              (by simpa [skewQ_gt _ hij, hlam_ss] using hdx_νx hrs.ne')
              (fun q ↦ by simp [dx])
              (fun l ↦ by
                have h1 : ∀ t : Fin n, dx t (1 : A) = 0 := fun t ↦
                  twistedDeriv_one_eq_zero (νx t).toAlgHom (dx t) (hdx_leib t)
                have hx_s : dx s (x l) = if l = s then 1 else 0 := by simp [dx]
                have hx_r : dx r (x l) = if l = r then 1 else 0 := by simp [dx]
                rw [hx_r, hx_s]
                split_ifs <;> simp [h1]) y }
  refine TwistedExteriorForm.isDifferentiallySmooth data hs.finiteType hs.gkDim_eq (fun r ↦ ?_)
    (fun y hy ↦ ?_)
  · induction r using Fin.cases with
    | zero =>
      refine ⟨ι Polynomial.X, fun j ↦ ?_⟩
      induction j using Fin.cases with
      | zero => simp [data, dt]
      | succ s => simp [data, dx, Fin.succ_ne_zero s]
    | succ r =>
      refine ⟨x r, fun j ↦ ?_⟩
      induction j using Fin.cases with
      | zero => simp [data, dt, (Fin.succ_ne_zero r).symm]
      | succ s =>
        simp only [data, Fin.cases_succ, dx, singleVarTwistedDeriv_var, Fin.succ_inj]
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr, Ne.symm hsr]
  · refine spbw_connected_of_poly h νt.toAlgHom dt hdt_leib hνt_C
      (fun r ↦ by simp [dt]) (fun i ↦ by simp [dt])
      (fun s ↦ (νx s).toAlgHom) dx (fun s i ↦ (c i s)⁻¹)
      (fun s i ↦ -(((c i s)⁻¹ : kˣ) : k) * qk i s s) hdx_leib
      (fun s i his ↦ hνx_gt s i his) hνx_self (fun s i ↦ by simp [dx])
      (hy 0) (fun s ↦ hy s.succ)

/-- Differential smoothness master theorem for two-variable skew PBW extensions
`IsTwoVarSkewPBW h a b p c q0 qk` over a characteristic-zero field `k`. -/
theorem IsTwoVarSkewPBW.isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (νt : Fin 2 → (A ≃ₐ[k] A))
    (hνt_C : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f)
    (hνt_x : ∀ (l : Fin 2) (i : Fin n), νt l (x i) = (a i l : k) • x i)
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
      νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j →
      νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s))
    (hcomm_tt : ∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y))
    (hcomm_tx : ∀ (l : Fin 2) (s : Fin n), ∀ y : A, νt l (νx s y) = νx s (νt l y))
    (hcomm_xx : ∀ r s : Fin n, ∀ y : A, νx r (νx s y) = νx s (νx r y))
    (hqk_zero : ∀ i j s : Fin n, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A := by
  have : Nontrivial A := ⟨⟨ι 1, ι 0, fun e ↦ one_ne_zero (h.injective (by simpa using e))⟩⟩
  have hCi : ∀ t : k, ι (MvPolynomial.C t) = algebraMap k A t := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hνt_C' : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), (νt l).toAlgHom (ι f) = ι f := hνt_C
  have hνt_x' : ∀ (l : Fin 2) (i : Fin n),
      (νt l).toAlgHom (x i) = (a i l : k) • x i := hνt_x
  have hνx_C' : ∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
      (νx s).toAlgHom (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f) :=
    hνx_C
  have hνx_self' : ∀ s : Fin n, (νx s).toAlgHom (x s) = x s := hνx_self
  have hνx_lt' : ∀ s j : Fin n, s < j →
      (νx s).toAlgHom (x j) = (c s j : k) • x j + algebraMap k A (qk s j s) := hνx_lt
  have hνx_gt' : ∀ s i : Fin n, i < s →
      (νx s).toAlgHom (x i) =
        ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s) := hνx_gt
  have hpd : ∀ (l : Fin 2) (q : MvPolynomial (Fin 2) k),
      (MvPolynomial.pderiv l).toLinearMap q = MvPolynomial.pderiv l q := fun _ _ ↦ rfl
  let dt : Fin 2 → (A →ₗ[k] A) := fun l ↦ twoVarTwistedDeriv hs (νt l).toAlgHom
    (ι.toLinearMap.comp (MvPolynomial.pderiv l).toLinearMap) (by simp)
    (fun r s ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hpd, MvPolynomial.pderiv_mul,
        map_add, map_mul, hνt_C' l])
    (fun _ ↦ 0)
    (fun i j ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hpd, MvPolynomial.pderiv_X]
      by_cases hjl : j = l
      · subst hjl; simp [hνt_x' j i]
      · simp [hjl])
    (fun i j _ ↦ by simp)
  let dx : Fin n → (A →ₗ[k] A) := fun s ↦ twoVarTwistedDeriv hs (νx s).toAlgHom
    0 rfl (fun _ _ ↦ by simp) (fun i ↦ if i = s then 1 else 0)
    (fun i j ↦ by
      by_cases his : i = s
      · subst his
        simp only [LinearMap.zero_apply, ↓reduceIte, hνx_C']
        induction j using Fin.cases with
        | zero =>
          rw [mv2DiagAffineEquiv_symm_X_zero, map_mul, map_sub]
          simp only [hCi, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
            Algebra.smul_def]
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
            one_mul, sub_add_cancel]
        | succ j =>
          obtain rfl : j = 0 := Subsingleton.elim j 0
          rw [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, mv2DiagAffineEquiv_symm_X_one,
            map_mul, map_sub]
          simp only [hCi, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
            Algebra.smul_def]
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
            one_mul, sub_add_cancel]
      · simp [his])
    (fun i j hij ↦ by
      by_cases hsi : s = i
      · subst hsi
        have hsj : j ≠ s := hij.ne'
        simp only [↓reduceIte, hsj, hνx_lt' s j hij]
        rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
        simp [Algebra.algebraMap_eq_smul_one]
      · by_cases hsj : s = j
        · subst hsj
          simp only [↓reduceIte, Ne.symm hsi, hνx_gt' s i hij, mul_zero, zero_mul, one_mul,
            zero_add, add_zero, Units.smul_def, Algebra.smul_def]
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
          have hcinv : (c i s : k) * ((c i s)⁻¹ : kˣ) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          simp only [↓reduceIte, mul_one]
          rw [mul_add, ← mul_assoc, ← map_mul, hcinv, map_one, one_mul, ← map_mul,
            ← mul_assoc, mul_neg, hcinv, neg_one_mul, map_neg, add_assoc, neg_add_cancel, add_zero]
        · have hs0 : qk i j s = 0 := hqk_zero i j s hij hsi hsj
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun l _ hls ↦ by simp [hls])]
          simp [Ne.symm hsi, Ne.symm hsj, hs0])
  have hdt_leib : ∀ (l : Fin 2) (u v : A), dt l (u * v) = dt l u * v + νt l u * dt l v :=
    fun l ↦ twoVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdx_leib : ∀ (s : Fin n) (u v : A), dx s (u * v) = dx s u * v + νx s u * dx s v :=
    fun s ↦ twoVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  let νAll : Fin (n + 2) → (A ≃ₐ[k] A) :=
    Fin.cases (νt 0) (Fin.cases (νt 1) νx)
  let dAll : Fin (n + 2) → (A →ₗ[k] A) :=
    Fin.cases (dt 0) (Fin.cases (dt 1) dx)
  let lam : Fin (n + 2) → Fin (n + 2) → kˣ := Fin.cases
    (Fin.cases 1 (Fin.cases 1 (fun j ↦ a j 0)))
    (Fin.cases (Fin.cases 1 (Fin.cases 1 (fun j ↦ a j 1)))
      (fun i ↦ Fin.cases (a i 0)⁻¹ (Fin.cases (a i 1)⁻¹ (fun j ↦ c i j))))
  have hlam_01 : lam 0 (Fin.succ 0) = 1 := rfl
  have hlam_0s : ∀ s : Fin n, lam 0 s.succ.succ = a s 0 := fun s ↦ rfl
  have hlam_1s : ∀ s : Fin n, lam (Fin.succ 0) s.succ.succ = a s 1 := fun s ↦ rfl
  have hlam_ss : ∀ i j : Fin n, lam i.succ.succ j.succ.succ = c i j := fun i j ↦ rfl
  have hdt_νt : ∀ (l l' : Fin 2) (y : A), dt l (νt l' y) = νt l' (dt l y) := fun l l' y ↦ by
    have h1 := spbw_twistedDeriv_intertwine h (νt l).toAlgHom (νt l').toAlgHom
      (dt l) 1 (fun z ↦ (hcomm_tt l' l z).symm) (hdt_leib l)
      (fun r ↦ by simp [dt, hνt_C' l'])
      (fun i ↦ by
        rw [hνt_x' l' i, map_smul]
        simp [dt]) y
    exact h1.trans (one_smul k _)
  have hdx_νt : ∀ (l : Fin 2) (s : Fin n) (y : A),
      dx s (νt l y) = (a s l : k) • νt l (dx s y) := fun l s ↦
    spbw_twistedDeriv_intertwine h (νx s).toAlgHom (νt l).toAlgHom (dx s) (a s l : k)
      (fun y ↦ (hcomm_tx l s y).symm) (hdx_leib s)
      (fun r ↦ by simp [dx, hνt_C' l])
      (fun i ↦ by
        rw [hνt_x' l i, map_smul]
        simp only [dx, twoVarTwistedDeriv_var]
        by_cases his : i = s
        · subst his; simp
        · simp [his])
  have hdt_νx : ∀ (l : Fin 2) (s : Fin n) (y : A),
      dt l (νx s y) = (((a s l)⁻¹ : kˣ) : k) • νx s (dt l y) := fun l s ↦
    spbw_twistedDeriv_intertwine h (νt l).toAlgHom (νx s).toAlgHom (dt l) (((a s l)⁻¹ : kˣ) : k)
      (fun y ↦ hcomm_tx l s y) (hdt_leib l)
      (fun r ↦ by
        rw [hνx_C' s r]
        simp only [dt, twoVarTwistedDeriv_ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hpd]
        rw [mv2_pderiv_diagAffineEquiv_symm, map_smul, hνx_C' s]
        fin_cases l <;> rfl)
      (fun i ↦ by
        have hdt_x : dt l (x i) = 0 := by simp [dt]
        rw [hdt_x, map_zero, smul_zero]
        have h1 : dt l (1 : A) = 0 := twistedDeriv_one_eq_zero (νt l).toAlgHom (dt l) (hdt_leib l)
        rcases lt_trichotomy i s with his | his | hsi
        · rw [hνx_gt' s i his, Units.smul_def, map_add, map_smul, hdt_x, smul_zero, zero_add,
            Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
        · rw [his, hνx_self' s, ← his, hdt_x]
        · rw [hνx_lt' s i hsi, map_add, map_smul, hdt_x, smul_zero, zero_add,
            Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero])
  have hdx_νx : ∀ {r s : Fin n}, r ≠ s → ∀ y : A,
      dx s (νx r y) = (skewQ lam r.succ.succ s.succ.succ : k) • νx r (dx s y) := fun {r s} hrs ↦
    spbw_twistedDeriv_intertwine h (νx s).toAlgHom (νx r).toAlgHom (dx s)
      (skewQ lam r.succ.succ s.succ.succ : k) (fun y ↦ hcomm_xx s r y) (hdx_leib s)
      (fun r' ↦ by simp [dx, hνx_C' r r'])
      (fun i ↦ by
        have h1 : dx s (1 : A) = 0 := twistedDeriv_one_eq_zero (νx s).toAlgHom (dx s) (hdx_leib s)
        have hxi : ∀ j : Fin n, dx s (x j) = if j = s then 1 else 0 := fun j ↦ by simp [dx]
        have hcon : ∀ (u₀ w₀ : k) (j : Fin n),
            dx s (u₀ • x j + algebraMap k A w₀) = if j = s then u₀ • 1 else 0 := fun u₀ w₀ j ↦ by
          rw [map_add, map_smul, hxi j, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
            add_zero]
          by_cases hjs : j = s <;> simp [hjs]
        rcases lt_trichotomy i r with hir | hir | hri
        · rw [hνx_gt' r i hir, Units.smul_def, hcon, hxi i]
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, map_one,
              skewQ_gt _ (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hir)), hlam_ss]
          · simp [his]
        · rw [hir, hνx_self' r, ← hir, hxi i]
          have his : i ≠ s := fun h0 ↦ hrs (hir.symm.trans h0)
          simp only [his, ↓reduceIte, map_zero, smul_zero]
        · rw [hνx_lt' r i hri, hcon, hxi i]
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, map_one,
              skewQ_lt _ (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hri)), hlam_ss]
          · simp [his])
  have h0_lt_1 : (0 : Fin (n + 2)) < Fin.succ 0 := Fin.succ_pos 0
  have h1_succ_lt : ∀ s : Fin n, (Fin.succ 0 : Fin (n + 2)) < s.succ.succ := fun s ↦
    Fin.succ_lt_succ_iff.mpr (Fin.succ_pos s)
  let data : TwistedMultiDerivation k A (n + 2) :=
    { ν := νAll
      partialDeriv := dAll
      lam := lam
      ν_comm := fun i j y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            induction j using Fin.cases with
            | zero => exact hcomm_tt 0 1 y
            | succ s => exact hcomm_tx 0 s y
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact hcomm_tt 1 0 y
            | succ j =>
              induction j using Fin.cases with
              | zero => rfl
              | succ s => exact hcomm_tx 1 s y
          | succ r =>
            induction j using Fin.cases with
            | zero => exact (hcomm_tx 0 r y).symm
            | succ j =>
              induction j using Fin.cases with
              | zero => exact (hcomm_tx 1 r y).symm
              | succ s => exact hcomm_xx r s y
      partialDeriv_leibniz := fun i u v ↦ by
        induction i using Fin.cases with
        | zero => exact hdt_leib 0 u v
        | succ i =>
          induction i using Fin.cases with
          | zero => exact hdt_leib 1 u v
          | succ s => exact hdx_leib s u v
      partialDeriv_ν := fun {i j} hij y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            induction j using Fin.cases with
            | zero =>
              rw [skewQ_lt _ h0_lt_1, hlam_01, Units.val_one, one_smul]
              exact hdt_νt 1 0 y
            | succ s =>
              rw [skewQ_lt _ (Fin.succ_pos s.succ), hlam_0s]
              exact hdx_νt 0 s y
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              rw [skewQ_gt _ h0_lt_1, hlam_01, inv_one, Units.val_one, one_smul]
              exact hdt_νt 0 1 y
            | succ j =>
              induction j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ s =>
                rw [skewQ_lt _ (h1_succ_lt s), hlam_1s]
                exact hdx_νt 1 s y
          | succ r =>
            induction j using Fin.cases with
            | zero =>
              rw [skewQ_gt _ (Fin.succ_pos r.succ), hlam_0s]
              exact hdt_νx 0 r y
            | succ j =>
              induction j using Fin.cases with
              | zero =>
                rw [skewQ_gt _ (h1_succ_lt r), hlam_1s]
                exact hdt_νx 1 r y
              | succ s =>
                exact hdx_νx (fun hre ↦ hij (congrArg Fin.succ (congrArg Fin.succ hre))) y
      partialDeriv_comm := fun {i j} hij y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j =>
            induction j using Fin.cases with
            | zero =>
              refine spbw_twistedDeriv_comm h (νt 1).toAlgHom (νt 0).toAlgHom (dt 1) (dt 0)
                (1 : k) (1 : k) (mul_one 1) (fun z ↦ hcomm_tt 1 0 z) (hdt_leib 1) (hdt_leib 0)
                (fun z ↦ by simpa using hdt_νt 1 0 z) (fun z ↦ by simpa using hdt_νt 0 1 z)
                (fun r ↦ by simp [dt, MvPolynomial.pderiv_comm])
                (fun l ↦ by simp [dt]) y
            | succ s =>
              refine spbw_twistedDeriv_comm h (νx s).toAlgHom (νt 0).toAlgHom (dx s) (dt 0)
                (a s 0 : k) (((a s 0)⁻¹ : kˣ) : k) (by simp) (fun z ↦ (hcomm_tx 0 s z).symm)
                (hdx_leib s) (hdt_leib 0) (hdx_νt 0 s) (hdt_νx 0 s)
                (fun r ↦ by simp [dt, dx])
                (fun l ↦ by
                  have hdt_l : dt 0 (x l) = 0 := by simp [dt]
                  have hdx_l : dx s (x l) = if l = s then 1 else 0 := by simp [dx]
                  rw [hdt_l, hdx_l, map_zero]
                  split_ifs <;>
                    simp [twistedDeriv_one_eq_zero (νt 0).toAlgHom (dt 0) (hdt_leib 0)]) y
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (Fin.zero_le _).not_gt
            | succ j =>
              induction j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ s =>
                refine spbw_twistedDeriv_comm h (νx s).toAlgHom (νt 1).toAlgHom (dx s) (dt 1)
                  (a s 1 : k) (((a s 1)⁻¹ : kˣ) : k) (by simp) (fun z ↦ (hcomm_tx 1 s z).symm)
                  (hdx_leib s) (hdt_leib 1) (hdx_νt 1 s) (hdt_νx 1 s)
                  (fun r ↦ by simp [dt, dx])
                  (fun l ↦ by
                    have hdt_l : dt 1 (x l) = 0 := by simp [dt]
                    have hdx_l : dx s (x l) = if l = s then 1 else 0 := by simp [dx]
                    rw [hdt_l, hdx_l, map_zero]
                    split_ifs <;>
                      simp [twistedDeriv_one_eq_zero (νt 1).toAlgHom (dt 1) (hdt_leib 1)]) y
          | succ r =>
            induction j using Fin.cases with
            | zero => exact absurd hij (Fin.zero_le _).not_gt
            | succ j =>
              induction j using Fin.cases with
              | zero => exact absurd hij (h1_succ_lt r).not_gt
              | succ s =>
                have hrs : r < s := Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hij)
                refine spbw_twistedDeriv_comm h (νx s).toAlgHom (νx r).toAlgHom (dx s) (dx r)
                  (c r s : k) (((c r s)⁻¹ : kˣ) : k) (by simp) (fun z ↦ hcomm_xx s r z)
                  (hdx_leib s) (hdx_leib r)
                  (by simpa [skewQ_lt _ hij, hlam_ss] using hdx_νx hrs.ne)
                  (by simpa [skewQ_gt _ hij, hlam_ss] using hdx_νx hrs.ne')
                  (fun q ↦ by simp [dx])
                  (fun l ↦ by
                    have h1 : ∀ t : Fin n, dx t (1 : A) = 0 := fun t ↦
                      twistedDeriv_one_eq_zero (νx t).toAlgHom (dx t) (hdx_leib t)
                    have hx_s : dx s (x l) = if l = s then 1 else 0 := by simp [dx]
                    have hx_r : dx r (x l) = if l = r then 1 else 0 := by simp [dx]
                    rw [hx_r, hx_s]
                    split_ifs <;> simp [h1]) y }
  refine TwistedExteriorForm.isDifferentiallySmooth data hs.finiteType hs.gkDim_eq (fun r ↦ ?_)
    (fun y hy ↦ ?_)
  · induction r using Fin.cases with
    | zero =>
      refine ⟨ι (MvPolynomial.X 0), fun j ↦ ?_⟩
      induction j using Fin.cases with
      | zero => simp [data, dAll, dt, MvPolynomial.pderiv_X]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          change dt 1 (ι (MvPolynomial.X 0)) = if (Fin.succ 0 : Fin (n + 2)) = 0 then 1 else 0
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          simp [dt, MvPolynomial.pderiv_X]
        | succ s => simp [data, dAll, dx, Fin.succ_ne_zero s.succ]
    | succ r =>
      induction r using Fin.cases with
      | zero =>
        refine ⟨ι (MvPolynomial.X 1), fun j ↦ ?_⟩
        induction j using Fin.cases with
        | zero => simp [data, dAll, dt, MvPolynomial.pderiv_X]
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            change dt 1 (ι (MvPolynomial.X 1)) =
              if (Fin.succ 0 : Fin (n + 2)) = Fin.succ 0 then 1 else 0
            simp [dt, MvPolynomial.pderiv_X]
          | succ s =>
            change dx s (ι (MvPolynomial.X 1)) = if s.succ.succ = Fin.succ 0 then 1 else 0
            simp only [dx, twoVarTwistedDeriv_ι, LinearMap.zero_apply, Fin.succ_inj,
              Fin.succ_ne_zero, ↓reduceIte]
      | succ r =>
        refine ⟨x r, fun j ↦ ?_⟩
        induction j using Fin.cases with
        | zero => simp [data, dAll, dt, (Fin.succ_ne_zero r.succ).symm]
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            change dt 1 (x r) = if (Fin.succ 0 : Fin (n + 2)) = r.succ.succ then 1 else 0
            simp only [dt, twoVarTwistedDeriv_var, Fin.succ_inj, (Fin.succ_ne_zero r).symm,
              ↓reduceIte]
          | succ s =>
            simp only [data, dAll, Fin.cases_succ, dx, twoVarTwistedDeriv_var, Fin.succ_inj]
            by_cases hsr : s = r
            · subst hsr; simp
            · simp [hsr, Ne.symm hsr]
  · refine spbw_connected_of_mvPoly h (fun l ↦ (νt l).toAlgHom) dt hdt_leib hνt_C
      (fun l q ↦ by simp [dt]) (fun l i ↦ by simp [dt])
      (fun s ↦ (νx s).toAlgHom) dx (fun s i ↦ (c i s)⁻¹)
      (fun s i ↦ -(((c i s)⁻¹ : kˣ) : k) * qk i s s) hdx_leib
      (fun s i his ↦ hνx_gt s i his) hνx_self (fun s i ↦ by simp [dx])
      (fun l ↦ by fin_cases l <;> [exact hy 0; exact hy 1]) (fun s ↦ hy s.succ.succ)

end SmoothnessBridge

end Papers.arxiv_2409_18947
