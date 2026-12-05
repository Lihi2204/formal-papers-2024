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

public import Papers.arxiv_2409_18947.SmoothnessBridge

/-!
# Affine-Triangular Automorphism Lifting and Variable Commutation Conditions

This module provides two shared engines for Sections 3–4 of `arXiv:2409.18947v1`:

- `spbw_affineTriangular_algEquiv`: promotes any `k`-algebra endomorphism `φ : A →ₐ[k] A` on a skew
  PBW extension satisfying `φ (ι r) = ι (eR r)` (`eR : R ≃ₐ[k] R`) and
  `φ (x i) = (u i : k) • x i + ι (g i)` (`u i : kˣ`) directly to a `k`-algebra automorphism
  `A ≃ₐ[k] A`, eliminating redundant inverse-relation checks.
- `SkewPBWVarAutoConds`, `skewPBWVarAuto_hxx_iff`, and `skewPBWVarAuto_comm_var`: uniform
  `n`-generator variable-relation and commutation criteria for the maps `ν_{x_s}` across both
  Section 3 (`k[t]`) and Section 4 (`k[t₁, t₂]`), including the repaired upper-index index order in
  `(4.63)`.

## Main declarations

- `Papers.arxiv_2409_18947.spbw_affineTriangular_algEquiv`
- `Papers.arxiv_2409_18947.spbwVarU`, `Papers.arxiv_2409_18947.spbwVarW`
- `Papers.arxiv_2409_18947.SkewPBWVarAutoConds`
- `Papers.arxiv_2409_18947.skewPBWVarAuto_hxx_iff`
- `Papers.arxiv_2409_18947.skewPBWVarAuto_comm_var`

## Source correspondence

- `arXiv:2409.18947v1` (`main.tex`):
  - Automorphism extension checks and commutation of `ν_{x_s}` in Propositions
    `\ref{autoSkewPBW}`, `\ref{autoSkewPBWdim3}`, `\ref{autoSkewPBWdimn}`,
    `\ref{autoSkewPBW22}`, `\ref{autoSkewPBW23}`, and `\ref{autoSkewPBW2n}`.

## Formalization Notes

None (uses the corrected `(4.63)` index order documented in
`Papers.arxiv_2409_18947.ErrataHighDim` and `Papers/arxiv_2409_18947/README.md`).
-/

public section

namespace Papers.arxiv_2409_18947

open SkewPBW

section AffineTriangularEquiv

private lemma finsupp_split_min_auto {M : Type*} [Monoid M] {n : ℕ} (y : Fin n → M)
    {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    let i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
    let α' := α - Finsupp.single i₀ 1
    α i₀ ≠ 0 ∧ Finsupp.single i₀ 1 + α' = α ∧ α'.degree + 1 = α.degree ∧
      (∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) ∧ monomial y α = y i₀ * monomial y α' := by
  have hne := Finsupp.support_nonempty_iff.mpr hα
  let i₀ := α.support.min' hne
  let α' := α - Finsupp.single i₀ 1
  have hi₀ : α i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hα_eq : Finsupp.single i₀ 1 + α' = α := by
    ext m; by_cases hm : m = i₀ <;> simp [α', hm]; omega
  have hdeg : α'.degree + 1 = α.degree := by
    have hs : (Finsupp.single i₀ 1).degree + α'.degree = α.degree := by rw [← map_add, hα_eq]
    simp only [Finsupp.degree_single] at hs; omega
  have hle : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m := fun m hm ↦ by_contra fun hlt ↦
    hlt (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [α', h0] at hm))
  exact ⟨hi₀, hα_eq, hdeg, hle,
    by conv_lhs => rw [← hα_eq]; exact (mul_monomial_of_le y hle).symm⟩

private lemma spbw_affineTriangular_monomial {k R A : Type*} [CommRing k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φ : A →ₐ[k] A)
    (u : Fin n → kˣ) (g : Fin n → R)
    (hφ_x : ∀ i : Fin n, φ (x i) = (u i : k) • x i + ι (g i)) :
    ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree ≤ d →
      ∃ rem : A,
        φ (monomial x α) = (∏ j : Fin n, (u j : k) ^ α j) • monomial x α + rem ∧
          ∀ γ ∈ (h.coords rem).support, γ.degree < α.degree := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α hαd
    by_cases hα : α = 0
    · subst hα
      refine ⟨0, ?_, by simp⟩
      simp
    · obtain ⟨_, hα_eq, hdeg_α', hi₀_le, hmon_eq⟩ := finsupp_split_min_auto x hα
      set i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
      set α' := α - Finsupp.single i₀ 1
      obtain ⟨rem', hφ_α', hrem'_deg⟩ := ih α'.degree (by omega) α' le_rfl
      have hdeg_ι_le : ∀ (r : R) (a : A), h.deg (ι r * a) ≤ h.deg a := fun r a ↦ by
        rw [h.deg_def, h.deg_def, Finset.sup_le_iff]
        intro γ hγ
        rw [show ι r * a = ι.toRingHom r * a from rfl, h.coords_ι_mul] at hγ
        exact Finset.le_sup (Finsupp.support_smul hγ)
      have hdeg_smul_le : ∀ (c : k) (a : A), h.deg (c • a) ≤ h.deg a := fun c a ↦ by
        rw [Algebra.smul_def, ← ι.commutes c]
        exact hdeg_ι_le _ a
      have hdeg_mon : h.deg (monomial x α') ≤ α'.degree := by
        rw [h.deg_def, h.coords_monomial, Finset.sup_le_iff]
        intro γ hγ
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
        exact le_rfl
      have hdeg_rem' : rem' = 0 ∨ h.deg rem' < α'.degree := by
        by_cases hα'0 : α' = 0
        · refine Or.inl ?_
          rw [← h.coords_eq_iff, h.coords_zero]
          ext γ
          by_contra hγ0
          have hlt := hrem'_deg γ (Finsupp.mem_support_iff.mpr hγ0)
          rw [hα'0, map_zero] at hlt
          omega
        · refine Or.inr ?_
          have hα'_pos : 0 < α'.degree := by
            obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hα'0
            exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
          rw [h.deg_def, Finset.sup_lt_iff hα'_pos]
          exact fun γ hγ ↦ hrem'_deg γ hγ
      have hU : (u i₀ : k) * ∏ j : Fin n, (u j : k) ^ α' j = ∏ j : Fin n, (u j : k) ^ α j := by
        have hmul : (u i₀ : k) = ∏ j : Fin n, (u j : k) ^ (Finsupp.single i₀ 1) j := by
          rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
          · simp
          · intro j _ hji; simp [hji]
        rw [hmul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← pow_add, ← Finsupp.add_apply, hα_eq]
      let rem : A := (u i₀ : k) • (x i₀ * rem') +
        (∏ j : Fin n, (u j : k) ^ α' j) • (ι (g i₀) * monomial x α') + ι (g i₀) * rem'
      refine ⟨rem, ?_, fun γ hγ ↦ ?_⟩
      · calc φ (monomial x α) = φ (x i₀) * φ (monomial x α') := by rw [hmon_eq, map_mul]
          _ = ((u i₀ : k) • x i₀ + ι (g i₀)) * ((∏ j : Fin n, (u j : k) ^ α' j) • monomial x α' +
                rem') := by rw [hφ_x i₀, hφ_α']
          _ = ((u i₀ : k) * ∏ j : Fin n, (u j : k) ^ α' j) • (x i₀ * monomial x α') + rem := by
                simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
                rw [smul_smul, mul_comm (∏ j : Fin n, (u j : k) ^ α' j) (u i₀ : k)]
                dsimp only [rem]; abel
          _ = (∏ j : Fin n, (u j : k) ^ α j) • monomial x α + rem := by
                rw [hU, mul_monomial_of_le x hi₀_le, hα_eq]
      · have hrem_deg : h.deg rem < α.degree := by
          have h1 : h.deg ((u i₀ : k) • (x i₀ * rem')) < α.degree := by
            rcases hdeg_rem' with rfl | hr'
            · simp only [mul_zero, smul_zero, h.deg_zero]
              omega
            · have hx_deg : h.deg (x i₀) ≤ 1 := by
                rw [h.deg_def, h.coords_var, Finset.sup_le_iff]
                intro γ hγ
                obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
                simp
              calc h.deg ((u i₀ : k) • (x i₀ * rem')) ≤ h.deg (x i₀ * rem') :=
                      hdeg_smul_le _ _
                _ ≤ h.deg (x i₀) + h.deg rem' := spbw_coords_mul_deg_le h (x i₀) rem'
                _ < α.degree := by omega
          have h2 : h.deg ((∏ j : Fin n, (u j : k) ^ α' j) •
              (ι (g i₀) * monomial x α')) < α.degree := by
            calc h.deg ((∏ j : Fin n, (u j : k) ^ α' j) • (ι (g i₀) * monomial x α'))
                ≤ h.deg (ι (g i₀) * monomial x α') := hdeg_smul_le _ _
              _ ≤ h.deg (monomial x α') := hdeg_ι_le _ _
              _ < α.degree := lt_of_le_of_lt hdeg_mon (by omega)
          have h3 : h.deg (ι (g i₀) * rem') < α.degree := by
            rcases hdeg_rem' with rfl | hr'
            · simp only [mul_zero, h.deg_zero]
              omega
            · exact (hdeg_ι_le _ _).trans_lt (hr'.trans (by omega))
          exact (h.deg_add_le _ _).trans_lt
            (max_lt ((h.deg_add_le _ _).trans_lt (max_lt h1 h2)) h3)
        exact lt_of_le_of_lt (by rw [h.deg_def]; exact Finset.le_sup hγ) hrem_deg

private lemma finsupp_finset_sum_apply_auto {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

/-- Promote any `k`-algebra endomorphism `φ : A →ₐ[k] A` on a skew PBW extension sending
`ι r ↦ ι (eR r)` (`eR : R ≃ₐ[k] R`) and `x i ↦ (u i : k) • x i + ι (g i)` (`u i : kˣ`) to a
`k`-algebra automorphism `A ≃ₐ[k] A`. -/
noncomputable def spbw_affineTriangular_algEquiv {k R A : Type*} [Field k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φ : A →ₐ[k] A) (eR : R ≃ₐ[k] R)
    (u : Fin n → kˣ) (g : Fin n → R) (hφ_ι : ∀ r : R, φ (ι r) = ι (eR r))
    (hφ_x : ∀ i : Fin n, φ (x i) = (u i : k) • x i + ι (g i)) : A ≃ₐ[k] A := by
  classical
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hne : (h.coords a).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
      ha0 (by rw [← h.coords_eq_iff, h0, h.coords_zero])
    let α₀ := h.exp a
    have hα₀_supp : α₀ ∈ (h.coords a).support := by
      obtain ⟨β, hβ, hsup⟩ := Finset.exists_mem_eq_sup (h.coords a).support hne
        MonomialOrder.degLex.toSyn
      change h.exp a ∈ (h.coords a).support
      rw [h.exp_def, hsup, AddEquiv.symm_apply_apply]; exact hβ
    have hα₀_deg : α₀.degree = h.deg a := (h.deg_eq_degree_exp a).symm
    have hα_deg : ∀ α ∈ (h.coords a).support, α.degree ≤ α₀.degree := fun α hα ↦ by
      rw [hα₀_deg, h.deg_def]; exact Finset.le_sup hα
    have hcoord0 : h.coords (φ a) α₀ = 0 := by rw [ha, h.coords_zero, Finsupp.zero_apply]
    have hφa_sum : h.coords (φ a) α₀ =
        ∑ α ∈ (h.coords a).support, h.coords (φ (ι (h.coords a α) * monomial x α)) α₀ := by
      conv_lhs => rw [h.coords_spec a, Finsupp.sum, map_sum, h.coords_finset_sum]
      change (∑ α ∈ (h.coords a).support, h.coords (φ (ι (h.coords a α) * monomial x α))) α₀ = _
      exact finsupp_finset_sum_apply_auto (h.coords a).support
        (fun α ↦ h.coords (φ (ι (h.coords a α) * monomial x α))) α₀
    have hterm : ∀ α ∈ (h.coords a).support,
        h.coords (φ (ι (h.coords a α) * monomial x α)) α₀ =
          if α = α₀ then (∏ j : Fin n, (u j : k) ^ α₀ j) • eR (h.coords a α₀) else 0 :=
      fun α hα ↦ by
        obtain ⟨rem, hφm, hrem⟩ := spbw_affineTriangular_monomial h φ u g hφ_x α.degree α le_rfl
        have hι_rem : h.coords (ι (eR (h.coords a α)) * rem) α₀ = 0 := by
          change h.coords (ι.toRingHom (eR (h.coords a α)) * rem) α₀ = 0
          rw [h.coords_ι_mul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hm : α₀ ∈ (h.coords rem).support
          · exfalso
            exact absurd (hrem α₀ hm) (not_lt_of_ge (hα_deg α hα))
          · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
        have hmul : φ (ι (h.coords a α) * monomial x α) =
            ι.toRingHom ((∏ j : Fin n, (u j : k) ^ α j) • eR (h.coords a α)) * monomial x α +
              ι (eR (h.coords a α)) * rem := by
          rw [map_mul, hφ_ι, hφm, mul_add]
          congr 1
          rw [mul_smul_comm, ← smul_mul_assoc, ← map_smul ι]; rfl
        rw [hmul, h.coords_add, Finsupp.add_apply, h.coords_ι_mul_monomial, hι_rem, add_zero]
        split_ifs with hEq
        · subst hEq; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hEq)]
    rw [hφa_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord0
    simp only [hα₀_supp, ↓reduceIte] at hcoord0
    have hU : IsUnit (∏ j : Fin n, (u j : k) ^ α₀ j) := by
      rw [show (∏ j : Fin n, (u j : k) ^ α₀ j) = ((∏ j : Fin n, u j ^ α₀ j : kˣ) : k) by
        push_cast; rfl]
      exact Units.isUnit _
    obtain ⟨U, hU_eq⟩ := hU
    have he0 : eR (h.coords a α₀) = 0 := by
      have hact := congrArg (fun r : R ↦ ((U⁻¹ : kˣ) : k) • r) hcoord0
      rw [smul_smul, ← hU_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
        smul_zero] at hact
      exact hact
    exact Finsupp.mem_support_iff.mp hα₀_supp (eR.injective (he0.trans (map_zero eR).symm))
  have hsurj : Function.Surjective φ := fun a ↦ by
    have hmem : a ∈ φ.range := by
      have hι : ∀ r : R, ι r ∈ φ.range := fun r ↦
        ⟨ι (eR.symm r), by change φ (ι (eR.symm r)) = ι r; rw [hφ_ι, eR.apply_symm_apply]⟩
      have hx : ∀ i : Fin n, x i ∈ φ.range := fun i ↦ by
        refine ⟨(((u i)⁻¹ : kˣ) : k) • (x i - ι (eR.symm (g i))), ?_⟩
        change φ ((((u i)⁻¹ : kˣ) : k) • (x i - ι (eR.symm (g i)))) = x i
        rw [map_smul, map_sub, hφ_x, hφ_ι, eR.apply_symm_apply, add_sub_cancel_right,
          smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      have hmon : ∀ α : Fin n →₀ ℕ, monomial x α ∈ φ.range := fun α ↦ by
        rw [monomial_def]
        exact φ.range.list_prod_mem fun y hy ↦ by
          rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
          exact φ.range.pow_mem (hx i) (α i)
      rw [h.coords_spec a, Finsupp.sum]
      exact φ.range.sum_mem fun α _ ↦ φ.range.mul_mem (hι (h.coords a α)) (hmon α)
    exact hmem
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

theorem spbw_affineTriangular_algEquiv_apply {k R A : Type*} [Field k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φ : A →ₐ[k] A) (eR : R ≃ₐ[k] R)
    (u : Fin n → kˣ) (g : Fin n → R) (hφ_ι : ∀ r : R, φ (ι r) = ι (eR r))
    (hφ_x : ∀ i : Fin n, φ (x i) = (u i : k) • x i + ι (g i)) (a : A) :
    spbw_affineTriangular_algEquiv h φ eR u g hφ_ι hφ_x a = φ a := by
  dsimp only [spbw_affineTriangular_algEquiv]
  exact AlgEquiv.ofBijective_apply φ _ a

end AffineTriangularEquiv

section VarAutoConds

/-- Extended scalar commutation factor `c_{s,r}` for `s, r : Fin n` (`c_{s,s} = 1` and
`c_{s,r} = c_{r,s}⁻¹` for `r < s`). -/
def spbwVarU {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ) (s r : Fin n) : kˣ :=
  if _ : s < r then c s r else if _ : r < s then (c r s)⁻¹ else 1

/-- Extended linear remainder `q_{s,r}^{(s)}` for `s, r : Fin n` (`0` on diagonal and
`-c_{r,s}⁻¹ q_{r,s}^{(s)}` for `r < s`). -/
def spbwVarW {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (qk : Fin n → Fin n → Fin n → k) (s r : Fin n) : k :=
  if _ : s < r then qk s r s else if _ : r < s then -(((c r s)⁻¹ : kˣ) : k) * qk r s s else 0

@[simp] theorem spbwVarU_self {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (s : Fin n) : spbwVarU c s s = 1 := by
  simp [spbwVarU]

theorem spbwVarU_of_lt {k : Type*} [Field k] {n : ℕ} {c : Fin n → Fin n → kˣ}
    {s r : Fin n} (hsr : s < r) : spbwVarU c s r = c s r := by
  simp [spbwVarU, hsr]

theorem spbwVarU_of_gt {k : Type*} [Field k] {n : ℕ} {c : Fin n → Fin n → kˣ}
    {s r : Fin n} (hrs : r < s) : spbwVarU c s r = (c r s)⁻¹ := by
  simp [spbwVarU, hrs, not_lt.mpr hrs.le]

@[simp] theorem spbwVarW_self {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (qk : Fin n → Fin n → Fin n → k) (s : Fin n) : spbwVarW c qk s s = 0 := by
  simp [spbwVarW]

theorem spbwVarW_of_lt {k : Type*} [Field k] {n : ℕ} {c : Fin n → Fin n → kˣ}
    {qk : Fin n → Fin n → Fin n → k} {s r : Fin n} (hsr : s < r) :
    spbwVarW c qk s r = qk s r s := by
  simp [spbwVarW, hsr]

theorem spbwVarW_of_gt {k : Type*} [Field k] {n : ℕ} {c : Fin n → Fin n → kˣ}
    {qk : Fin n → Fin n → Fin n → k} {s r : Fin n} (hrs : r < s) :
    spbwVarW c qk s r = -(((c r s)⁻¹ : kˣ) : k) * qk r s s := by
  simp [spbwVarW, hrs, not_lt.mpr hrs.le]

/-- Necessary and sufficient conditions for the variable automorphisms `ν_{x_s}` to respect the
variable commutation relations `x_j x_i = c_{i,j} x_i x_j + q0_{i,j} + ∑ l, qk_{i,j}^l x_l`
(`i < j`), capturing `(4.59)–(4.63)` with the corrected index order in `(4.63)`. -/
def SkewPBWVarAutoSlice {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) (s i j : Fin n) : Prop :=
  (s ≠ i → s ≠ j → ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
  ((spbwVarU c s j : k) - 1) * qk i j i = spbwVarW c qk s j * ((c i j : k) - 1) ∧
  ((spbwVarU c s i : k) - 1) * qk i j j = spbwVarW c qk s i * ((c i j : k) - 1) ∧
  (∀ l : Fin n, l ≠ s → l ≠ i → l ≠ j →
    ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s l : k)) * qk i j l = 0) ∧
  ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j +
    (1 - (c i j : k)) * spbwVarW c qk s i * spbwVarW c qk s j -
    ∑ l : Fin n, qk i j l * spbwVarW c qk s l = 0

theorem skewPBWVarAutoSlice_def {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) (s i j : Fin n) :
    SkewPBWVarAutoSlice c q0 qk s i j =
      ((s ≠ i → s ≠ j → ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
       ((spbwVarU c s j : k) - 1) * qk i j i = spbwVarW c qk s j * ((c i j : k) - 1) ∧
       ((spbwVarU c s i : k) - 1) * qk i j j = spbwVarW c qk s i * ((c i j : k) - 1) ∧
       (∀ l : Fin n, l ≠ s → l ≠ i → l ≠ j →
         ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s l : k)) * qk i j l = 0) ∧
       ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j +
         (1 - (c i j : k)) * spbwVarW c qk s i * spbwVarW c qk s j -
         ∑ l : Fin n, qk i j l * spbwVarW c qk s l = 0) := by
  rfl

theorem skewPBWVarAutoSlice_iff {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) (s i j : Fin n) :
    SkewPBWVarAutoSlice c q0 qk s i j ↔
      (s ≠ i → s ≠ j → ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
      ((spbwVarU c s j : k) - 1) * qk i j i = spbwVarW c qk s j * ((c i j : k) - 1) ∧
      ((spbwVarU c s i : k) - 1) * qk i j j = spbwVarW c qk s i * ((c i j : k) - 1) ∧
      (∀ l : Fin n, l ≠ s → l ≠ i → l ≠ j →
        ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s l : k)) * qk i j l = 0) ∧
      ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j +
        (1 - (c i j : k)) * spbwVarW c qk s i * spbwVarW c qk s j -
        ∑ l : Fin n, qk i j l * spbwVarW c qk s l = 0 := by
  exact Iff.rfl

/-- Complete variable-relation compatibility condition `∀ s i j, i < j → SkewPBWVarAutoSlice`. -/
def SkewPBWVarAutoConds {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  ∀ s i j : Fin n, i < j → SkewPBWVarAutoSlice c q0 qk s i j

theorem skewPBWVarAutoConds_def {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    SkewPBWVarAutoConds c q0 qk =
      (∀ s i j : Fin n, i < j → SkewPBWVarAutoSlice c q0 qk s i j) := by
  rfl

theorem skewPBWVarAutoConds_iff {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    SkewPBWVarAutoConds c q0 qk ↔
      ∀ s i j : Fin n, i < j → SkewPBWVarAutoSlice c q0 qk s i j := by
  exact Iff.rfl

private lemma algebraMap_mul_var_eq {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [FaithfulSMul k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (c0 : k) (c1 : Fin n → k) :
    algebraMap k A c0 + ∑ l : Fin n, algebraMap k A (c1 l) * x l = 0 ↔
      c0 = 0 ∧ ∀ l : Fin n, c1 l = 0 := by
  constructor
  · intro heq
    have hιc : ∀ t : k, algebraMap k A t = ι.toRingHom (algebraMap k R t) := fun t ↦
      (ι.commutes t).symm
    have hcoord := congrArg h.coords heq
    simp only [h.coords_add, h.coords_finset_sum, h.coords_zero, hιc, h.coords_ι,
      ← monomial_single_one x, h.coords_ι_mul_monomial] at hcoord
    have hne : ∀ l : Fin n, (Finsupp.single l 1 : Fin n →₀ ℕ) ≠ 0 := fun l h0 ↦ by
      have hl := congrArg (fun f : Fin n →₀ ℕ ↦ f l) h0; simp at hl
    have hc0 : algebraMap k R c0 = 0 := by
      have h0 := congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f 0) hcoord
      rw [Finsupp.add_apply, finsupp_finset_sum_apply_auto, Finsupp.zero_apply] at h0
      simpa [hne] using h0
    refine ⟨FaithfulSMul.algebraMap_injective k R (by simpa using hc0), fun l ↦ ?_⟩
    have hl := congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f (Finsupp.single l 1)) hcoord
    have hs : ∀ m : Fin n, (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single l 1 ↔ m = l :=
      fun m ↦ ⟨fun hm ↦ by by_contra hml; have := congrArg (fun f ↦ f m) hm; simp [hml] at this,
        fun hm ↦ hm ▸ rfl⟩
    have hcl : algebraMap k R (c1 l) = 0 := by
      rw [Finsupp.add_apply, finsupp_finset_sum_apply_auto, Finsupp.zero_apply] at hl
      simpa [(hne l).symm, Finsupp.single_apply, hs] using hl
    exact FaithfulSMul.algebraMap_injective k R (by simpa using hcl)
  · rintro ⟨rfl, hc1⟩
    simp [hc1]

/-- Equivalence between `ν_{x_s}` preserving the variable relation `(i, j)` (`i < j`) and
`SkewPBWVarAutoSlice c q0 qk s i j`. -/
theorem skewPBWVarAuto_hxx_iff {k R A : Type*} [Field k] [CommRing R] [Algebra k R]
    [FaithfulSMul k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k)
    (hxx_base : ∀ i j : Fin n, i < j →
      x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
        ∑ r : Fin n, qk i j r • x r)
    (s i j : Fin n) (hij : i < j) :
    (let yx : Fin n → A :=
      fun r ↦ (spbwVarU c s r : k) • x r + algebraMap k A (spbwVarW c qk s r)
     yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
       ∑ r : Fin n, qk i j r • yx r) ↔ SkewPBWVarAutoSlice c q0 qk s i j := by
  dsimp only
  let u := fun r : Fin n ↦ (spbwVarU c s r : k)
  let w := fun r : Fin n ↦ spbwVarW c qk s r
  let C0 : k := (u j * u i - 1) * q0 i j + (1 - (c i j : k)) * w i * w j -
    ∑ l : Fin n, qk i j l * w l
  let C1 : Fin n → k := fun l ↦
    (u j * u i - u l) * qk i j l +
      (if l = j then u j * w i * (1 - (c i j : k)) else 0) +
      (if l = i then u i * w j * (1 - (c i j : k)) else 0)
  have hdiff : ((u j • x j + algebraMap k A (w j)) * (u i • x i + algebraMap k A (w i))) -
      ((c i j : k) • ((u i • x i + algebraMap k A (w i)) * (u j • x j + algebraMap k A (w j))) +
        algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • (u l • x l + algebraMap k A (w l))) =
      algebraMap k A C0 + ∑ l : Fin n, algebraMap k A (C1 l) * x l := by
    have hsm1 : ∀ t : k, algebraMap k A t = t • (1 : A) := fun t ↦
      Algebra.algebraMap_eq_smul_one t
    have hsmx : ∀ (t : k) (a : A), algebraMap k A t * a = t • a := fun t a ↦
      (Algebra.smul_def t a).symm
    have hxji : x j * x i = (c i j : k) • (x i * x j) + q0 i j • (1 : A) +
        ∑ l : Fin n, qk i j l • x l := by
      simpa [hsm1] using hxx_base i j hij
    have h1 : (u j • x j + algebraMap k A (w j)) * (u i • x i + algebraMap k A (w i)) =
        (u j * u i * (c i j : k)) • (x i * x j) + (u j * u i * q0 i j) • (1 : A) +
          ∑ l : Fin n, (u j * u i * qk i j l) • x l +
          (u j * w i) • x j + (u i * w j) • x i + (w i * w j) • (1 : A) := by
      simp only [hsm1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
        one_mul, hxji, smul_add, Finset.smul_sum]
      have h1a : u i * (u j * (c i j : k)) = u j * u i * (c i j : k) := by ring
      have h1b : u i * (u j * q0 i j) = u j * u i * q0 i j := by ring
      have h1c : ∀ l : Fin n, u i * (u j * qk i j l) = u j * u i * qk i j l := fun _ ↦ by ring
      have h1d : w i * u j = u j * w i := by ring
      simp_rw [h1a, h1b, h1c, h1d]
      abel
    have h2 : (c i j : k) •
          ((u i • x i + algebraMap k A (w i)) * (u j • x j + algebraMap k A (w j))) =
        (u j * u i * (c i j : k)) • (x i * x j) +
          (u j * w i * (c i j : k)) • x j + (u i * w j * (c i j : k)) • x i +
          ((c i j : k) * w i * w j) • (1 : A) := by
      simp only [hsm1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        mul_one, one_mul]
      have ha1 : (c i j : k) * (u j * u i) = u j * u i * (c i j : k) := by ring
      have ha2 : (c i j : k) * (u j * w i) = u j * w i * (c i j : k) := by ring
      have ha3 : (c i j : k) * (w j * u i) = u i * w j * (c i j : k) := by ring
      have ha4 : (c i j : k) * (w j * w i) = (c i j : k) * w i * w j := by ring
      rw [ha1, ha2, ha3, ha4]
      abel
    have h3 : algebraMap k A (q0 i j) +
          ∑ l : Fin n, qk i j l • (u l • x l + algebraMap k A (w l)) =
        (q0 i j + ∑ l : Fin n, qk i j l * w l) • (1 : A) +
          ∑ l : Fin n, (qk i j l * u l) • x l := by
      simp only [hsm1, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [add_smul]; abel
    have h23 : ((c i j : k) •
          ((u i • x i + algebraMap k A (w i)) * (u j • x j + algebraMap k A (w j))) +
        algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • (u l • x l + algebraMap k A (w l))) =
        (u j * u i * (c i j : k)) • (x i * x j) +
          (u j * w i * (c i j : k)) • x j + (u i * w j * (c i j : k)) • x i +
          ((c i j : k) * w i * w j) • (1 : A) +
          (q0 i j + ∑ l : Fin n, qk i j l * w l) • (1 : A) +
          ∑ l : Fin n, (qk i j l * u l) • x l := by
      rw [add_assoc, h2, h3]; abel
    have h4 : algebraMap k A C0 + ∑ l : Fin n, algebraMap k A (C1 l) * x l =
        C0 • (1 : A) + ∑ l : Fin n, ((u j * u i - u l) * qk i j l) • x l +
          (u j * w i * (1 - (c i j : k))) • x j + (u i * w j * (1 - (c i j : k))) • x i := by
      rw [hsm1 C0]
      simp_rw [hsmx]
      have hs : (∑ l : Fin n, C1 l • x l) =
          ∑ l : Fin n, (((u j * u i - u l) * qk i j l) • x l +
            (if l = j then (u j * w i * (1 - (c i j : k))) • x l else 0) +
            (if l = i then (u i * w j * (1 - (c i j : k))) • x l else 0)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [C1]
        by_cases hlj : l = j <;> by_cases hli : l = i <;> simp [hlj, hli, add_smul]
      rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', add_assoc]
    rw [h1, h23, h4]
    have hC0 : C0 • (1 : A) = ((u j * u i * q0 i j) • (1 : A) + (w i * w j) • (1 : A)) -
        (((c i j : k) * w i * w j) • (1 : A) +
          (q0 i j + ∑ l : Fin n, qk i j l * w l) • (1 : A)) := by
      dsimp only [C0]
      simp only [← add_smul, ← sub_smul]
      congr 1; ring
    have hxj : (u j * w i * (1 - (c i j : k))) • x j =
        (u j * w i) • x j - (u j * w i * (c i j : k)) • x j := by
      rw [← sub_smul]; congr 1; ring
    have hxi : (u i * w j * (1 - (c i j : k))) • x i =
        (u i * w j) • x i - (u i * w j * (c i j : k)) • x i := by
      rw [← sub_smul]; congr 1; ring
    have hxs : (∑ l : Fin n, ((u j * u i - u l) * qk i j l) • x l) =
        (∑ l : Fin n, (u j * u i * qk i j l) • x l) - ∑ l : Fin n, (qk i j l * u l) • x l := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← sub_smul]; congr 1; ring
    rw [hC0, hxj, hxi, hxs]
    abel
  rw [← sub_eq_zero, hdiff, algebraMap_mul_var_eq h]
  have hci : (c i j : k) * ((c i j : k)⁻¹) = 1 := mul_inv_cancel₀ (c i j).ne_zero
  constructor
  · rintro ⟨hc0, hc1⟩
    refine ⟨fun hsi hsj ↦ ?_, ?_, ?_, fun l hls hli hlj ↦ ?_, hc0⟩
    · have hs := hc1 s
      simpa only [C1, u, spbwVarU_self, Units.val_one, hsi, hsj, ↓reduceIte, add_zero] using hs
    · by_cases hsi : s = i
      · have hwj : w j = qk i j i := by dsimp only [w]; rw [hsi, spbwVarW_of_lt hij]
        have huj : u j = (c i j : k) := by dsimp only [u]; rw [hsi, spbwVarU_of_lt hij]
        change (u j - 1) * qk i j i = w j * ((c i j : k) - 1)
        rw [hwj, huj, mul_comm]
      · have hi := hc1 i
        have hC1i : C1 i = (u j * u i - u i) * qk i j i + u i * w j * (1 - (c i j : k)) := by
          dsimp only [C1]; simp only [hij.ne, ↓reduceIte, add_zero]
        have hfac : u i * (((u j - 1) * qk i j i) - w j * ((c i j : k) - 1)) = 0 := by
          calc u i * (((u j - 1) * qk i j i) - w j * ((c i j : k) - 1))
              = C1 i := by rw [hC1i]; ring
            _ = 0 := hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (spbwVarU c s i).ne_zero)
    · by_cases hsj : s = j
      · have hwi : w i = -((c i j : k)⁻¹) * qk i j j := by
          dsimp only [w]; rw [hsj, spbwVarW_of_gt hij]; simp
        have hui : u i = ((c i j : k)⁻¹) := by
          dsimp only [u]; rw [hsj, spbwVarU_of_gt hij]; simp
        change (u i - 1) * qk i j j = w i * ((c i j : k) - 1)
        rw [hwi, hui]
        calc (((c i j : k)⁻¹) - 1) * qk i j j
            = (((c i j : k)⁻¹) - ((c i j : k) * (c i j : k)⁻¹)) * qk i j j := by rw [hci]
          _ = -((c i j : k)⁻¹) * qk i j j * ((c i j : k) - 1) := by ring
      · have hj := hc1 j
        have hC1j : C1 j = (u j * u i - u j) * qk i j j + u j * w i * (1 - (c i j : k)) := by
          dsimp only [C1]; simp only [hij.ne', ↓reduceIte, add_zero]
        have hfac : u j * (((u i - 1) * qk i j j) - w i * ((c i j : k) - 1)) = 0 := by
          calc u j * (((u i - 1) * qk i j j) - w i * ((c i j : k) - 1))
              = C1 j := by rw [hC1j]; ring
            _ = 0 := hj
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (spbwVarU c s j).ne_zero)
    · have hl := hc1 l
      simpa only [C1, hli, hlj, ↓reduceIte, add_zero] using hl
  · rintro ⟨hs, hi, hj, hl, hc0⟩
    refine ⟨hc0, fun l ↦ ?_⟩
    by_cases hli : l = i
    · rw [hli]
      dsimp only [C1]
      simp only [hij.ne, ↓reduceIte, add_zero]
      calc (u j * u i - u i) * qk i j i + u i * w j * (1 - (c i j : k))
          = u i * (((u j - 1) * qk i j i) - w j * ((c i j : k) - 1)) := by ring
        _ = 0 := by rw [hi, sub_self, mul_zero]
    · by_cases hlj : l = j
      · rw [hlj]
        dsimp only [C1]
        simp only [hij.ne', ↓reduceIte, add_zero]
        calc (u j * u i - u j) * qk i j j + u j * w i * (1 - (c i j : k))
            = u j * (((u i - 1) * qk i j j) - w i * ((c i j : k) - 1)) := by ring
          _ = 0 := by rw [hj, sub_self, mul_zero]
      · by_cases hls : l = s
        · rw [hls]
          have hsi : s ≠ i := fun h ↦ hli (hls.trans h)
          have hsj : s ≠ j := fun h ↦ hlj (hls.trans h)
          dsimp only [C1, u]
          simp only [spbwVarU_self, Units.val_one, hsi, hsj, ↓reduceIte, add_zero]
          exact hs hsi hsj
        · dsimp only [C1]
          simp only [hli, hlj, ↓reduceIte, add_zero]
          exact hl l hls hli hlj

/-- Generator commutation scalar identity `(u_{r,i} - 1) w_{s,i} = (u_{s,i} - 1) w_{r,i}` deduced
from `SkewPBWVarAutoConds`. -/
theorem skewPBWVarAuto_comm_var {k : Type*} [Field k] {n : ℕ} {c : Fin n → Fin n → kˣ}
    {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}
    (hc : SkewPBWVarAutoConds c q0 qk) (r s i : Fin n) :
    ((spbwVarU c r i : k) * spbwVarW c qk s i + spbwVarW c qk r i) =
      ((spbwVarU c s i : k) * spbwVarW c qk r i + spbwVarW c qk s i) := by
  have hsub : ((spbwVarU c r i : k) - 1) * spbwVarW c qk s i =
      ((spbwVarU c s i : k) - 1) * spbwVarW c qk r i →
      ((spbwVarU c r i : k) * spbwVarW c qk s i + spbwVarW c qk r i) =
        ((spbwVarU c s i : k) * spbwVarW c qk r i + spbwVarW c qk s i) := fun h ↦ by
    linear_combination h
  refine hsub ?_
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hsi : s = i
    · subst hsi; simp
    · rcases lt_trichotomy r s with hrs | rfl | hsr
      · rcases lt_trichotomy i r with hir | rfl | hri'
        · have h61 := (hc s i r hir).2.2.1
          have hci : ((c i r : k)⁻¹ - 1) = -((c i r : k)⁻¹) * ((c i r : k) - 1) := by
            have h0 := mul_inv_cancel₀ (c i r).ne_zero
            calc (c i r : k)⁻¹ - 1 = (c i r : k)⁻¹ - (c i r : k) * (c i r : k)⁻¹ := by rw [h0]
              _ = -((c i r : k)⁻¹) * ((c i r : k) - 1) := by ring
          rw [spbwVarU_of_gt hir, spbwVarW_of_gt (hir.trans hrs),
            spbwVarU_of_gt (hir.trans hrs), spbwVarW_of_gt hir,
            Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          rw [spbwVarU_of_gt (hir.trans hrs), spbwVarW_of_gt (hir.trans hrs),
            Units.val_inv_eq_inv_val] at h61
          rw [hci]
          calc -((c i r : k)⁻¹) * ((c i r : k) - 1) * (-((c i s : k)⁻¹) * qk i s s)
              = -((c i r : k)⁻¹) * ((-((c i s : k)⁻¹) * qk i s s) * ((c i r : k) - 1)) := by ring
            _ = -((c i r : k)⁻¹) * (((c i s : k)⁻¹ - 1) * qk i r r) := by rw [← h61]
            _ = ((c i s : k)⁻¹ - 1) * (-((c i r : k)⁻¹) * qk i r r) := by ring
        · exact absurd rfl hri
        · rcases lt_trichotomy i s with his | rfl | hsi'
          · have h60 := (hc s r i hri').2.1
            rw [spbwVarU_of_lt hri', spbwVarW_of_gt his, spbwVarU_of_gt his, spbwVarW_of_lt hri',
              Units.val_inv_eq_inv_val]
            rw [spbwVarU_of_gt his, spbwVarW_of_gt his, Units.val_inv_eq_inv_val] at h60
            linear_combination -h60
          · exact absurd rfl hsi
          · have h60 := (hc s r i hri').2.1
            rw [spbwVarU_of_lt hri', spbwVarW_of_lt hsi', spbwVarU_of_lt hsi',
              spbwVarW_of_lt hri']
            rw [spbwVarU_of_lt hsi', spbwVarW_of_lt hsi'] at h60
            linear_combination -h60
      · rfl
      · rcases lt_trichotomy i s with his | rfl | hsi'
        · have h61 := (hc r i s his).2.2.1
          have hci : ((c i s : k)⁻¹ - 1) = -((c i s : k)⁻¹) * ((c i s : k) - 1) := by
            have h0 := mul_inv_cancel₀ (c i s).ne_zero
            calc (c i s : k)⁻¹ - 1 = (c i s : k)⁻¹ - (c i s : k) * (c i s : k)⁻¹ := by rw [h0]
              _ = -((c i s : k)⁻¹) * ((c i s : k) - 1) := by ring
          rw [spbwVarU_of_gt (his.trans hsr), spbwVarW_of_gt his, spbwVarU_of_gt his,
            spbwVarW_of_gt (his.trans hsr), Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          rw [spbwVarU_of_gt (his.trans hsr), spbwVarW_of_gt (his.trans hsr),
            Units.val_inv_eq_inv_val] at h61
          rw [hci]
          calc (((c i r : k)⁻¹) - 1) * (-((c i s : k)⁻¹) * qk i s s)
              = -((c i s : k)⁻¹) * ((((c i r : k)⁻¹) - 1) * qk i s s) := by ring
            _ = -((c i s : k)⁻¹) * (-((c i r : k)⁻¹) * qk i r r * ((c i s : k) - 1)) := by
                rw [h61]
            _ = -((c i s : k)⁻¹) * ((c i s : k) - 1) * (-((c i r : k)⁻¹) * qk i r r) := by ring
        · exact absurd rfl hsi
        · rcases lt_trichotomy i r with hir | rfl | hri'
          · have h60 := (hc r s i hsi').2.1
            rw [spbwVarU_of_gt hir, spbwVarW_of_lt hsi', spbwVarU_of_lt hsi', spbwVarW_of_gt hir,
              Units.val_inv_eq_inv_val]
            rw [spbwVarU_of_gt hir, spbwVarW_of_gt hir, Units.val_inv_eq_inv_val] at h60
            linear_combination h60
          · exact absurd rfl hri
          · have h60 := (hc r s i hsi').2.1
            rw [spbwVarU_of_lt hri', spbwVarW_of_lt hsi', spbwVarU_of_lt hsi',
              spbwVarW_of_lt hri']
            rw [spbwVarU_of_lt hri', spbwVarW_of_lt hri'] at h60
            linear_combination h60

end VarAutoConds

end Papers.arxiv_2409_18947
