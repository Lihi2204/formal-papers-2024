module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Papers.arxiv_2405_15353.MultipleSource
public import Papers.arxiv_2405_15353.MultipleTarget

/-!
# General Sharing Contraction and Limit-Free Multiple-Source Bound

Appendix B (`\label{sec:appendix2}`, `lines 1232–1368`) of
J. P. Gollin, K. Hendrey, H. Huang, T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu,
*Sharing tea on a graph* (`arXiv:2405.15353v2`), establishing the stronger general-move
contraction $\phi_{w'}(w'(v)) \le \phi_w(w(v))$ and a direct, limit-free proof of
Proposition 3.5.

All declarations live in `namespace Papers.arxiv_2405_15353`.

## Main declarations

- `coeffProd`, `sum_coeffProd_eq`, `sum_coeffProd_mul_ge_of_isIntInterval`: telescoping
  sum-product identity and Chebyshev inequality on integer intervals.
- `phiMax_le_of_isSharingStep`: general sharing-move contraction
  $\phi_{w'}(w'(v)) \le \phi_w(w(v))$.
- `maxWeight_le_phiMax_direct`: direct, limit-free proof of $w^*(v) \le \phi_w(w(v))$.

## Source correspondence

- `\label{lem-ineq}` (`lines 1242–1274`): `sum_coeffProd_mul_ge_of_isIntInterval`.
- `\label{lem:strongphi}` (`lines 1277–1364`): `phiMax_le_of_isSharingStep`.
- Limit-free proof of `\label{prop:main2}` (`line 1367`): `maxWeight_le_phiMax_direct`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

section AppendixB

variable {V : Type*}

private lemma prod_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∏ i : Fin (n + 1), f i = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [huniv, Finset.prod_insert (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]),
    Finset.prod_map, mul_comm]
  rfl

private lemma sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [huniv, Finset.sum_insert (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]),
    Finset.sum_map, add_comm]
  rfl

/-! ### 1. Lemma B.1: Telescoping Sum-Product Inequality on Integer Intervals -/

/-- The $i$-th prefix-successor / suffix product
$\left(\prod_{j < i} (1 + d_j)\right)\left(\prod_{k > i} d_k\right)$ appearing in Lemma B.1. -/
noncomputable def coeffProd {t : ℕ} (d : Fin t → ℕ) (i : Fin t) : ℝ :=
  (∏ j ∈ Finset.Iio i, ((1 + d j : ℕ) : ℝ)) * (∏ k ∈ Finset.Ioi i, (d k : ℝ))

lemma coeffProd_nonneg {t : ℕ} (d : Fin t → ℕ) (i : Fin t) :
    0 ≤ coeffProd d i := by
  unfold coeffProd
  positivity

/-- Telescoping product identity (`lines 1256–1257`):
$\sum_{i=1}^t \left(\prod_{j < i} (1 + d_j)\right)\left(\prod_{k > i} d_k\right)
= \prod_{j=1}^t (1 + d_j) - \prod_{k=1}^t d_k$. -/
lemma sum_coeffProd_eq : ∀ {t : ℕ} (d : Fin t → ℕ),
    ∑ i : Fin t, coeffProd d i =
      (∏ j : Fin t, ((1 + d j : ℕ) : ℝ)) - (∏ k : Fin t, (d k : ℝ))
  | 0, d => by simp
  | t + 1, d => by
    rw [sum_fin_succ, prod_fin_succ, prod_fin_succ]
    set d' : Fin t → ℕ := fun j ↦ d j.castSucc
    have hcast : ∀ i : Fin t, coeffProd d i.castSucc = coeffProd d' i * (d (Fin.last t) : ℝ) := by
      intro i
      unfold coeffProd d'
      have hIio : Finset.Iio i.castSucc = (Finset.Iio i).map Fin.castSuccEmb := by
        ext k
        simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hk
          induction k using Fin.lastCases with
          | last => exact absurd hk (not_lt_of_ge (Fin.le_last _))
          | cast j => exact ⟨j, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact Fin.castSucc_lt_castSucc_iff.mpr hj
      have hIoi : Finset.Ioi i.castSucc =
          insert (Fin.last t) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hk
          induction k using Fin.lastCases with
          | last => exact Or.inl rfl
          | cast j => exact Or.inr ⟨j, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hj
      have hnotMem : Fin.last t ∉ (Finset.Ioi i).map Fin.castSuccEmb := by simp
      rw [hIio, Finset.prod_map, hIoi, Finset.prod_insert hnotMem, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply]
      ring
    have hlast : coeffProd d (Fin.last t) = ∏ j : Fin t, ((1 + d' j : ℕ) : ℝ) := by
      unfold coeffProd d'
      have hIio : Finset.Iio (Fin.last t) = Finset.univ.map Fin.castSuccEmb := by
        ext k
        simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply]
        constructor
        · intro hk
          induction k using Fin.lastCases with
          | last => exact absurd hk (lt_irrefl _)
          | cast j => exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          exact Fin.castSucc_lt_last j
      have hIoi : Finset.Ioi (Fin.last t) = ∅ := by
        ext k
        simp [not_lt_of_ge (Fin.le_last k)]
      rw [hIio, Finset.prod_map, hIoi, Finset.prod_empty, mul_one]
      rfl
    simp_rw [hcast]
    rw [← Finset.sum_mul, sum_coeffProd_eq d', hlast]
    push_cast
    ring

private lemma sum_coeffProd_perm {t : ℕ} (d : Fin t → ℕ) (τ : Fin t ≃ Fin t) :
    ∑ i : Fin t, coeffProd (d ∘ τ) i = ∑ i : Fin t, coeffProd d i := by
  rw [sum_coeffProd_eq, sum_coeffProd_eq]
  congr 1
  · exact Equiv.prod_comp τ (fun j ↦ ((1 + d j : ℕ) : ℝ))
  · exact Equiv.prod_comp τ (fun k ↦ (d k : ℝ))

private lemma sum_coeffProd_mul_swap_le {t : ℕ} (d : Fin t → ℕ) (w : Fin t → ℝ)
    {ℓ : ℕ} (hℓ : ℓ + 1 < t)
    (hd : d ⟨ℓ + 1, hℓ⟩ < d ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩)
    (hw : w ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ ≤ w ⟨ℓ + 1, hℓ⟩) :
    let τ := Equiv.swap (⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ : Fin t) ⟨ℓ + 1, hℓ⟩
    ∑ i : Fin t, coeffProd (d ∘ τ) i * w i ≤ ∑ i : Fin t, coeffProd d i * w i := by
  dsimp only
  let i₀ : Fin t := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩
  let i₁ : Fin t := ⟨ℓ + 1, hℓ⟩
  let τ : Fin t ≃ Fin t := Equiv.swap i₀ i₁
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
  let S₀₁ : Finset (Fin t) := {i₀, i₁}
  have hsplit : ∀ f : Fin t → ℝ,
      ∑ i : Fin t, f i = f i₀ + f i₁ + ∑ i ∈ Finset.univ \ S₀₁, f i := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀₁), add_comm]
    congr 1
    rw [Finset.sum_pair hi₀₁]
  rw [hsplit (fun i ↦ coeffProd (d ∘ τ) i * w i), hsplit (fun i ↦ coeffProd d i * w i)]
  have hrest : ∑ i ∈ Finset.univ \ S₀₁, coeffProd (d ∘ τ) i * w i =
      ∑ i ∈ Finset.univ \ S₀₁, coeffProd d i * w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [S₀₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hi
    have hne₀ : i ≠ i₀ := hi.1
    have hne₁ : i ≠ i₁ := hi.2
    have hcases : i.1 < ℓ ∨ ℓ + 1 < i.1 := by
      have : i.1 ≠ ℓ := fun h ↦ hne₀ (Fin.ext h)
      have : i.1 ≠ ℓ + 1 := fun h ↦ hne₁ (Fin.ext h)
      omega
    congr 1
    unfold coeffProd
    rcases hcases with hlt | hgt
    · have hIio : ∀ j ∈ Finset.Iio i, τ j = j := fun j hj ↦ by
        rw [Finset.mem_Iio, Fin.lt_def] at hj
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst h <;>
          dsimp [i₀, i₁] at hj <;> omega
      have hIoi_map : Finset.Ioi i = (Finset.Ioi i).map τ.toEmbedding := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hk
          refine ⟨τ k, ?_, Equiv.swap_apply_self _ _ _⟩
          by_cases hk₀ : k = i₀
          · subst hk₀; simp [τ, i₀, i₁, Fin.lt_def]; omega
          · by_cases hk₁ : k = i₁
            · subst hk₁; simp [τ, i₀, i₁, Fin.lt_def]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hk₀ hk₁]; exact hk
        · rintro ⟨j, hj, rfl⟩
          by_cases hj₀ : j = i₀
          · subst hj₀; simp [τ, i₀, i₁, Fin.lt_def]; omega
          · by_cases hj₁ : j = i₁
            · subst hj₁; simp [τ, i₀, i₁, Fin.lt_def]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hj₀ hj₁]; exact hj
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ by simp [hIio j hj]
      · conv_rhs => rw [hIoi_map, Finset.prod_map]
        rfl
    · have hIoi : ∀ k ∈ Finset.Ioi i, τ k = k := fun k hk ↦ by
        rw [Finset.mem_Ioi, Fin.lt_def] at hk
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst h <;>
          dsimp [i₀, i₁] at hk <;> omega
      have hIio_map : Finset.Iio i = (Finset.Iio i).map τ.toEmbedding := by
        ext k
        simp only [Finset.mem_Iio, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hk
          refine ⟨τ k, ?_, Equiv.swap_apply_self _ _ _⟩
          by_cases hk₀ : k = i₀
          · subst hk₀; simp [τ, i₀, i₁, Fin.lt_def]; omega
          · by_cases hk₁ : k = i₁
            · subst hk₁; simp [τ, i₀, i₁, Fin.lt_def]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hk₀ hk₁]; exact hk
        · rintro ⟨j, hj, rfl⟩
          by_cases hj₀ : j = i₀
          · subst hj₀; simp [τ, i₀, i₁, Fin.lt_def]; omega
          · by_cases hj₁ : j = i₁
            · subst hj₁; simp [τ, i₀, i₁, Fin.lt_def]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hj₀ hj₁]; exact hj
      congr 1
      · conv_rhs => rw [hIio_map, Finset.prod_map]
        rfl
      · refine Finset.prod_congr rfl fun k hk ↦ by simp [hIoi k hk]
  rw [hrest]
  have hIio_eq : ∀ j ∈ Finset.Iio i₀, τ j = j := fun j hj ↦ by
    rw [Finset.mem_Iio, Fin.lt_def] at hj
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst h <;>
      dsimp [i₀, i₁] at hj <;> omega
  have hIoi_eq : ∀ k ∈ Finset.Ioi i₁, τ k = k := fun k hk ↦ by
    rw [Finset.mem_Ioi, Fin.lt_def] at hk
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst h <;>
      dsimp [i₀, i₁] at hk <;> omega
  have hIoi_i₀ : Finset.Ioi i₀ = insert i₁ (Finset.Ioi i₁) := by
    ext k
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, i₀, i₁]
    omega
  have hIio_i₁ : Finset.Iio i₁ = insert i₀ (Finset.Iio i₀) := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, i₀, i₁]
    omega
  have hnot_i₁ : i₁ ∉ Finset.Ioi i₁ := Finset.notMem_Ioi_self
  have hnot_i₀ : i₀ ∉ Finset.Iio i₀ := Finset.notMem_Iio_self
  set P : ℝ :=
    (∏ j ∈ Finset.Iio i₀, ((1 + d j : ℕ) : ℝ)) * (∏ k ∈ Finset.Ioi i₁, (d k : ℝ))
  have hP_nonneg : 0 ≤ P := by unfold P; positivity
  have hc_i₀ : coeffProd d i₀ = P * (d i₁ : ℝ) := by
    unfold coeffProd P
    rw [hIoi_i₀, Finset.prod_insert hnot_i₁]
    ring
  have hc_i₁ : coeffProd d i₁ = P * ((1 + d i₀ : ℕ) : ℝ) := by
    unfold coeffProd P
    rw [hIio_i₁, Finset.prod_insert hnot_i₀]
    ring
  have hcτ_i₀ : coeffProd (d ∘ τ) i₀ = P * (d i₀ : ℝ) := by
    unfold coeffProd P
    rw [hIoi_i₀, Finset.prod_insert hnot_i₁]
    have hp1 : ∏ j ∈ Finset.Iio i₀, ((1 + (d ∘ τ) j : ℕ) : ℝ) =
        ∏ j ∈ Finset.Iio i₀, ((1 + d j : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hIio_eq j hj]
    have hp2 : ∏ k ∈ Finset.Ioi i₁, ((d ∘ τ) k : ℝ) = ∏ k ∈ Finset.Ioi i₁, (d k : ℝ) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [hIoi_eq k hk]
    rw [hp1, hp2]
    have hτi₁ : (d ∘ τ) i₁ = d i₀ := by simp [τ]
    rw [hτi₁]
    ring
  have hcτ_i₁ : coeffProd (d ∘ τ) i₁ = P * ((1 + d i₁ : ℕ) : ℝ) := by
    unfold coeffProd P
    rw [hIio_i₁, Finset.prod_insert hnot_i₀]
    have hp1 : ∏ j ∈ Finset.Iio i₀, ((1 + (d ∘ τ) j : ℕ) : ℝ) =
        ∏ j ∈ Finset.Iio i₀, ((1 + d j : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hIio_eq j hj]
    have hp2 : ∏ k ∈ Finset.Ioi i₁, ((d ∘ τ) k : ℝ) = ∏ k ∈ Finset.Ioi i₁, (d k : ℝ) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [hIoi_eq k hk]
    rw [hp1, hp2]
    have hτi₀ : (d ∘ τ) i₀ = d i₁ := by simp [τ]
    rw [hτi₀]
    ring
  rw [hc_i₀, hc_i₁, hcτ_i₀, hcτ_i₁]
  have hd_lt : (d i₁ : ℝ) < (d i₀ : ℝ) := by exact_mod_cast hd
  push_cast
  have hdiff :
      P * ((d i₁ : ℝ) * w i₀ + (1 + (d i₀ : ℝ)) * w i₁) -
      P * ((d i₀ : ℝ) * w i₀ + (1 + (d i₁ : ℝ)) * w i₁) =
      P * ((d i₀ : ℝ) - (d i₁ : ℝ)) * (w i₁ - w i₀) := by ring
  have hnonneg : 0 ≤ P * ((d i₀ : ℝ) - (d i₁ : ℝ)) * (w i₁ - w i₀) :=
    mul_nonneg (mul_nonneg hP_nonneg (by linarith)) (by linarith)
  linarith

private def invFinset {t : ℕ} (d : Fin t → ℕ) : Finset (Fin t × Fin t) :=
  Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 < p.2 ∧ d p.2 < d p.1

private lemma exists_adj_inversion {t : ℕ} (d : Fin t → ℕ) (hnot : ¬ Monotone d) :
    ∃ (ℓ : ℕ) (hℓ : ℓ + 1 < t), d ⟨ℓ + 1, hℓ⟩ < d ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ := by
  by_contra hall
  push Not at hall
  apply hnot
  intro a b hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact le_rfl
  | succ k ih =>
    have hb1 : a.1 + k < t := by omega
    let m : Fin t := ⟨a.1 + k, hb1⟩
    have hm_le : d a ≤ d m := ih (Fin.le_def.mpr (by dsimp [m]; omega)) rfl
    have hb_eq : b = ⟨(a.1 + k) + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb_eq]
    exact hm_le.trans (hall (a.1 + k) (by omega))

private lemma invFinset_swap_card_lt {t : ℕ} (d : Fin t → ℕ) {ℓ : ℕ} (hℓ : ℓ + 1 < t)
    (hd : d ⟨ℓ + 1, hℓ⟩ < d ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩) :
    (invFinset (d ∘ Equiv.swap (⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ : Fin t) ⟨ℓ + 1, hℓ⟩)).card <
      (invFinset d).card := by
  let i₀ : Fin t := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩
  let i₁ : Fin t := ⟨ℓ + 1, hℓ⟩
  have hi₀_val : i₀.1 = ℓ := rfl
  have hi₁_val : i₁.1 = ℓ + 1 := rfl
  let τ : Fin t ≃ Fin t := Equiv.swap i₀ i₁
  have hi₀₁ : i₀ < i₁ := Fin.lt_def.mpr (by omega)
  have hle : (invFinset (d ∘ τ)).card ≤ ((invFinset d).erase (i₀, i₁)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (τ p.1, τ p.2)) ?_ ?_
    · intro p hp
      have hp' : p ∈ invFinset (d ∘ τ) := Finset.mem_coe.mp hp
      rw [invFinset, Finset.mem_filter] at hp'
      obtain ⟨_, hp_lt, hp_d⟩ := hp'
      rw [Finset.mem_coe, Finset.mem_erase, invFinset, Finset.mem_filter]
      have hne_pair : ¬ (p.1 = i₀ ∧ p.2 = i₁) := by
        rintro ⟨hp1, hp2⟩
        simp only [Function.comp_apply, hp1, hp2, τ, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at hp_d
        exact Nat.lt_asymm hd hp_d
      refine ⟨?_, Finset.mem_univ _, ?_, hp_d⟩
      · intro h
        have h1 : τ p.1 = i₀ := (Prod.mk.inj h).1
        have h2 : τ p.2 = i₁ := (Prod.mk.inj h).2
        have hp1 : p.1 = i₁ := τ.injective (h1.trans (Equiv.swap_apply_right i₀ i₁).symm)
        have hp2 : p.2 = i₀ := τ.injective (h2.trans (Equiv.swap_apply_left i₀ i₁).symm)
        have h12 : p.1.1 < p.2.1 := Fin.lt_def.mp hp_lt
        rw [hp1, hp2] at h12
        omega
      · have h12 : p.1.1 < p.2.1 := Fin.lt_def.mp hp_lt
        dsimp only
        by_cases h1₀ : p.1 = i₀
        · rw [h1₀]
          have h2₁ : p.2 ≠ i₁ := fun h ↦ hne_pair ⟨h1₀, h⟩
          have h2_gt : ℓ + 1 < p.2.1 := by
            have : p.2.1 ≠ ℓ + 1 := fun h ↦ h2₁ (Fin.ext h)
            omega
          rw [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by have := congrArg Fin.val h; omega) h2₁]
          exact Fin.lt_def.mpr (by omega)
        · by_cases h1₁ : p.1 = i₁
          · rw [h1₁]
            have h2_gt : ℓ + 1 < p.2.1 := by omega
            rw [Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by have := congrArg Fin.val h; omega)
                (fun h ↦ by have := congrArg Fin.val h; omega)]
            exact Fin.lt_def.mpr (by omega)
          · by_cases h2₀ : p.2 = i₀
            · rw [h2₀]
              rw [Equiv.swap_apply_of_ne_of_ne h1₀ h1₁, Equiv.swap_apply_left]
              exact Fin.lt_def.mpr (by omega)
            · by_cases h2₁ : p.2 = i₁
              · rw [h2₁]
                rw [Equiv.swap_apply_of_ne_of_ne h1₀ h1₁, Equiv.swap_apply_right]
                have h1_lt : p.1.1 < ℓ := by
                  have : p.1.1 ≠ ℓ := fun h ↦ h1₀ (Fin.ext h)
                  omega
                exact Fin.lt_def.mpr (by omega)
              · rw [Equiv.swap_apply_of_ne_of_ne h1₀ h1₁, Equiv.swap_apply_of_ne_of_ne h2₀ h2₁]
                exact hp_lt
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (τ.injective h.1) (τ.injective h.2)
  have hmem01 : (i₀, i₁) ∈ invFinset d := by
    rw [invFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hi₀₁, hd⟩
  have hlt := Finset.card_erase_lt_of_mem hmem01
  exact lt_of_le_of_lt hle hlt

private lemma exists_monotone_perm_sum_le {t : ℕ} (w : Fin t → ℝ) (hw : Monotone w) :
    ∀ (n : ℕ) (d : Fin t → ℕ), (invFinset d).card ≤ n →
      ∃ τ : Fin t ≃ Fin t, Monotone (d ∘ τ) ∧
        ∑ i : Fin t, coeffProd (d ∘ τ) i * w i ≤ ∑ i : Fin t, coeffProd d i * w i
  | 0, d, hn => by
    have hmon : Monotone d := by
      by_contra hnot
      obtain ⟨ℓ, hℓ, hd⟩ := exists_adj_inversion d hnot
      have hmem : ((⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ : Fin t), ⟨ℓ + 1, hℓ⟩) ∈ invFinset d := by
        rw [invFinset, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega), hd⟩
      have hpos : 0 < (invFinset d).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    exact ⟨Equiv.refl _, hmon, le_rfl⟩
  | n + 1, d, hn => by
    by_cases hmon : Monotone d
    · exact ⟨Equiv.refl _, hmon, le_rfl⟩
    · obtain ⟨ℓ, hℓ, hd⟩ := exists_adj_inversion d hmon
      let i₀ : Fin t := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩
      let i₁ : Fin t := ⟨ℓ + 1, hℓ⟩
      let τ₁ : Fin t ≃ Fin t := Equiv.swap i₀ i₁
      have hcard_lt : (invFinset (d ∘ τ₁)).card < (invFinset d).card :=
        invFinset_swap_card_lt d hℓ hd
      obtain ⟨τ₂, hmon₂, hsum₂⟩ := exists_monotone_perm_sum_le w hw n (d ∘ τ₁) (by omega)
      refine ⟨τ₂.trans τ₁, ?_, ?_⟩
      · intro i j hij
        simp only [Function.comp_apply, Equiv.trans_apply]
        exact hmon₂ hij
      · have hstep1 :=
          sum_coeffProd_mul_swap_le d w hℓ hd (hw (Fin.le_def.mpr (by dsimp [i₀, i₁]; omega)))
        have hcomp : d ∘ (τ₂.trans τ₁) = (d ∘ τ₁) ∘ τ₂ :=
          funext fun x ↦ by simp only [Function.comp_apply, Equiv.trans_apply]
        rw [hcomp]
        exact hsum₂.trans hstep1

private lemma succ_le_of_monotone_of_isIntInterval {t : ℕ} {d : Fin t → ℕ}
    (hmon : Monotone d) (hint : IsIntInterval ((fun i ↦ (d i : ℤ)) '' Set.univ))
    {i : ℕ} (hi : i + 1 < t) :
    d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 := by
  obtain ⟨a, b, hI⟩ := hint
  by_contra hgt
  push Not at hgt
  let i₀ : Fin t := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin t := ⟨i + 1, hi⟩
  have hmem0 : (d i₀ : ℤ) ∈ Set.Icc a b := hI ▸ ⟨i₀, Set.mem_univ _, rfl⟩
  have hmem1 : (d i₁ : ℤ) ∈ Set.Icc a b := hI ▸ ⟨i₁, Set.mem_univ _, rfl⟩
  have hmem_target : ((d i₀ : ℤ) + 1) ∈ ((fun k ↦ (d k : ℤ)) '' Set.univ) := by
    rw [hI, Set.mem_Icc]
    rw [Set.mem_Icc] at hmem0 hmem1
    have hgt' : (d i₀ : ℤ) + 1 < (d i₁ : ℤ) := by exact_mod_cast hgt
    omega
  obtain ⟨m, _, hm⟩ := hmem_target
  have hm_eq : d m = d i₀ + 1 := by
    dsimp only at hm
    exact_mod_cast hm
  rcases le_or_gt m i₀ with hmi | him
  · have hm_le : d m ≤ d i₀ := hmon hmi
    omega
  · have him' : i₀.1 < m.1 := Fin.lt_def.mp him
    have hi₁_le : i₁ ≤ m := Fin.le_def.mpr (by dsimp [i₀, i₁] at him' ⊢; omega)
    have h1_le : d i₁ ≤ d m := hmon hi₁_le
    dsimp [i₀, i₁] at hgt h1_le hm_eq
    omega

private lemma monotone_coeffProd_of_isIntInterval {t : ℕ} {d : Fin t → ℕ}
    (hmon : Monotone d) (hint : IsIntInterval ((fun i ↦ (d i : ℤ)) '' Set.univ)) :
    Monotone (coeffProd d) := by
  intro a b hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact le_rfl
  | succ k ih =>
    have hm_lt : a.1 + k < t := by omega
    let m : Fin t := ⟨a.1 + k, hm_lt⟩
    have hm_le : coeffProd d a ≤ coeffProd d m :=
      ih (Fin.le_def.mpr (by dsimp [m]; omega)) rfl
    have hb_eq : b = ⟨(a.1 + k) + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb_eq]
    let m' : Fin t := ⟨(a.1 + k) + 1, by omega⟩
    have hstep_d : d m' ≤ 1 + d m := by
      have := succ_le_of_monotone_of_isIntInterval hmon hint (i := a.1 + k) (by omega)
      dsimp [m, m'] at this ⊢; omega
    have hIio_m' : Finset.Iio m' = insert m (Finset.Iio m) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, m, m']
      omega
    have hIoi_m : Finset.Ioi m = insert m' (Finset.Ioi m') := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, m, m']
      omega
    have hnot_m : m ∉ Finset.Iio m := Finset.notMem_Iio_self
    have hnot_m' : m' ∉ Finset.Ioi m' := Finset.notMem_Ioi_self
    have hcm : coeffProd d m =
        ((∏ j ∈ Finset.Iio m, ((1 + d j : ℕ) : ℝ)) * (∏ j ∈ Finset.Ioi m', (d j : ℝ))) *
          (d m' : ℝ) := by
      unfold coeffProd
      rw [hIoi_m, Finset.prod_insert hnot_m']
      ring
    have hcm' : coeffProd d m' =
        ((∏ j ∈ Finset.Iio m, ((1 + d j : ℕ) : ℝ)) * (∏ j ∈ Finset.Ioi m', (d j : ℝ))) *
          ((1 + d m : ℕ) : ℝ) := by
      unfold coeffProd
      rw [hIio_m', Finset.prod_insert hnot_m]
      ring
    have hstep_le : coeffProd d m ≤ coeffProd d m' := by
      rw [hcm, hcm']
      refine mul_le_mul_of_nonneg_left (by exact_mod_cast hstep_d) (by positivity)
    exact hm_le.trans hstep_le

private lemma chebyshev_sum_fin {t : ℕ} {c w : Fin t → ℝ} (hc : Monotone c) (hw : Monotone w) :
    (∑ i : Fin t, c i) * (∑ i : Fin t, w i) ≤ (t : ℝ) * ∑ i : Fin t, c i * w i := by
  have hnonneg : 0 ≤ ∑ i : Fin t, ∑ j : Fin t, (c i - c j) * (w i - w j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc hij)) (sub_nonpos.mpr (hw hij))
    · exact mul_nonneg (sub_nonneg.mpr (hc hji)) (sub_nonneg.mpr (hw hji))
  have hexpand :
      (∑ i : Fin t, ∑ j : Fin t, (c i - c j) * (w i - w j)) =
      2 * ((t : ℝ) * (∑ i : Fin t, c i * w i) - (∑ i : Fin t, c i) * (∑ i : Fin t, w i)) := by
    have hterm : ∀ i j : Fin t,
        (c i - c j) * (w i - w j) = c i * w i - c i * w j - c j * w i + c j * w j := fun i j ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    ring
  linarith

/-- Telescoping sum-product Chebyshev inequality on integer intervals: if
$t \ge 1$ (in particular $t \ge 2$), $d_1, \dots, d_t$ are integers forming an integer interval, and
$w_1 \le \dots \le w_t$ are reals, then
$$\sum_{i=1}^t \left(\prod_{j=1}^{i-1} (1 + d_j)\right)\left(\prod_{k=i+1}^t d_k\right) w_i
\ge \left(\sum_{i=1}^t \left(\prod_{j=1}^{i-1} (1 + d_j)\right)
  \left(\prod_{k=i+1}^t d_k\right)\right)
\frac{1}{t} \sum_{i=1}^t w_i.$$ -/
theorem sum_coeffProd_mul_ge_of_isIntInterval {t : ℕ} (ht : 1 ≤ t) (d : Fin t → ℕ)
    (hd_int : IsIntInterval ((fun i ↦ (d i : ℤ)) '' Set.univ))
    (w : Fin t → ℝ) (hw_mono : Monotone w) :
    (∑ i : Fin t, coeffProd d i) * ((1 / (t : ℝ)) * ∑ i : Fin t, w i) ≤
      ∑ i : Fin t, coeffProd d i * w i := by
  obtain ⟨τ, hmon_d, hsum_le⟩ :=
    exists_monotone_perm_sum_le w hw_mono (invFinset d).card d le_rfl
  have hint_perm : IsIntInterval ((fun i ↦ ((d ∘ τ) i : ℤ)) '' Set.univ) := by
    have himg : ((fun i ↦ ((d ∘ τ) i : ℤ)) '' Set.univ) = ((fun i ↦ (d i : ℤ)) '' Set.univ) := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨τ.symm i, by simpa using hi⟩⟩
    rw [himg]
    exact hd_int
  have hmon_c : Monotone (coeffProd (d ∘ τ)) :=
    monotone_coeffProd_of_isIntInterval hmon_d hint_perm
  have hcheb := chebyshev_sum_fin hmon_c hw_mono
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  rw [← sum_coeffProd_perm d τ]
  have hmul : (∑ i : Fin t, coeffProd (d ∘ τ) i) * ((1 / (t : ℝ)) * ∑ i : Fin t, w i) =
      ((∑ i : Fin t, coeffProd (d ∘ τ) i) * (∑ i : Fin t, w i)) / (t : ℝ) := by ring
  rw [hmul, div_le_iff₀ ht_pos]
  nlinarith

/-! ### 2. Lemma B.2: Contraction Under General Sharing Moves -/

private lemma prod_one_add_pos {t : ℕ} (d : Fin t → ℕ) :
    0 < ∏ i : Fin t, ((d i : ℝ) + 1) := by
  refine Finset.prod_pos fun i _ ↦ ?_
  positivity

private lemma prod_dist_div_one_add_le_inv {t : ℕ} (ht : 1 ≤ t) (d : Fin t → ℕ)
    (hd_pos : ∀ i : Fin t, 1 ≤ d i) (hd1 : ∃ i : Fin t, d i = 1)
    (hd_int : IsIntInterval ((fun i ↦ (d i : ℤ)) '' Set.univ)) :
    ∏ i : Fin t, (d i : ℝ) / ((d i : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
  obtain ⟨τ, hmon_d, _⟩ :=
    exists_monotone_perm_sum_le (fun _ : Fin t ↦ (0 : ℝ)) (fun _ _ _ ↦ le_rfl)
      (invFinset d).card d le_rfl
  have hprod_eq : ∏ i : Fin t, (d i : ℝ) / ((d i : ℝ) + 1) =
      ∏ i : Fin t, ((d ∘ τ) i : ℝ) / (((d ∘ τ) i : ℝ) + 1) :=
    (Equiv.prod_comp τ (fun i : Fin t ↦ (d i : ℝ) / ((d i : ℝ) + 1))).symm
  rw [hprod_eq]
  set d' : Fin t → ℕ := d ∘ τ
  have hint' : IsIntInterval ((fun i ↦ (d' i : ℤ)) '' Set.univ) := by
    have himg : ((fun i ↦ (d' i : ℤ)) '' Set.univ) = ((fun i ↦ (d i : ℤ)) '' Set.univ) := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, d', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨τ.symm i, by simpa using hi⟩⟩
    rw [himg]; exact hd_int
  have ht0 : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  have hd'0 : d' ⟨0, ht0⟩ = 1 := by
    obtain ⟨j₀, hj₀⟩ := hd1
    have hle1 : d' ⟨0, ht0⟩ ≤ d' (τ.symm j₀) := hmon_d (Fin.le_def.mpr (Nat.zero_le _))
    have hj₀' : d' (τ.symm j₀) = 1 := by simp [d', hj₀]
    have hge1 : 1 ≤ d' ⟨0, ht0⟩ := hd_pos _
    omega
  have hd'_le : ∀ i : Fin t, d' i ≤ i.1 + 1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simpa using hd'0.le
    | succ k ih =>
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 := succ_le_of_monotone_of_isIntInterval hmon_d hint' (i := k) hk
      dsimp only at h1 h2 ⊢
      omega
  have hterm_le : ∀ i : Fin t,
      (d' i : ℝ) / ((d' i : ℝ) + 1) ≤ ((i.1 + 1 : ℕ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) + 1) := by
    intro i
    have h1 : (d' i : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hd'_le i
    have hpos1 : (0 : ℝ) < (d' i : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    nlinarith
  have hprod_le : ∏ i : Fin t, (d' i : ℝ) / ((d' i : ℝ) + 1) ≤
      ∏ i : Fin t, ((i.1 + 1 : ℕ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) + 1) := by
    suffices h : ∀ (n : ℕ) (f : Fin n → ℝ),
        (∀ i, 0 ≤ f i) →
        (∀ i, f i ≤ ((i.1 + 1 : ℕ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) + 1)) →
        ∏ i : Fin n, f i ≤ ∏ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) + 1) from
      h t (fun i ↦ (d' i : ℝ) / ((d' i : ℝ) + 1)) (fun i ↦ by positivity) hterm_le
    intro n
    induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      intro f hf0 hfle
      rw [prod_fin_succ, prod_fin_succ]
      simp only [Fin.val_castSucc]
      exact mul_le_mul
        (ih (fun i ↦ f i.castSucc) (fun i ↦ hf0 _) (fun i ↦ hfle i.castSucc))
        (hfle (Fin.last n)) (hf0 _) (by positivity)
  have htelescope : ∀ n : ℕ,
      (∏ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_fin_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
  exact hprod_le.trans_eq (htelescope t)

private lemma pathTargetFun_eq_coeffProd (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) (a : ℝ) :
    let d : Fin xs.length → ℕ := fun i ↦ G.dist (xs[i]) v
    pathTargetFun G v w xs a =
      (∏ i : Fin xs.length, (d i : ℝ) / ((d i : ℝ) + 1)) * a +
        (∑ i : Fin xs.length, coeffProd d i * (w (xs[i]) : ℝ)) /
          ∏ i : Fin xs.length, ((d i : ℝ) + 1) := by
  dsimp only
  set t := xs.length
  let d : Fin t → ℕ := fun i ↦ G.dist (xs[i]) v
  rw [pathTargetFun_eq_sum_prod]
  congr 1
  have hden_pos : (0 : ℝ) < ∏ m : Fin t, ((d m : ℝ) + 1) := prod_one_add_pos d
  rw [eq_div_iff hden_pos.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huniv_split : (Finset.univ : Finset (Fin t)) =
      Finset.Iio i ∪ insert i (Finset.Ioi i) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]
    omega
  have hdisj : Disjoint (Finset.Iio i) (insert i (Finset.Ioi i)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_Ioi] at hk1 hk2
    omega
  have hnot_i : i ∉ Finset.Ioi i := Finset.notMem_Ioi_self
  have hprod_den : (∏ m : Fin t, ((d m : ℝ) + 1)) =
      (∏ j ∈ Finset.Iio i, ((d j : ℝ) + 1)) * ((d i : ℝ) + 1) *
        (∏ k ∈ Finset.Ioi i, ((d k : ℝ) + 1)) := by
    conv_lhs => rw [huniv_split, Finset.prod_union hdisj, Finset.prod_insert hnot_i]
    ring
  have hprod_num : (∏ k ∈ Finset.Ioi i, (d k : ℝ) / ((d k : ℝ) + 1)) *
      (∏ k ∈ Finset.Ioi i, ((d k : ℝ) + 1)) = ∏ k ∈ Finset.Ioi i, (d k : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (d k : ℝ) + 1 ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hk
  have hpre_eq : (∏ j ∈ Finset.Iio i, ((1 + d j : ℕ) : ℝ)) =
      ∏ j ∈ Finset.Iio i, ((d j : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hdi : (d i : ℝ) + 1 ≠ 0 := by positivity
  rw [hprod_den]
  unfold coeffProd
  rw [hpre_eq]
  calc
    (∏ k ∈ Finset.Ioi i, (d k : ℝ) / ((d k : ℝ) + 1)) * ((w (xs[i]) : ℝ) / ((d i : ℝ) + 1)) *
        ((∏ j ∈ Finset.Iio i, ((d j : ℝ) + 1)) * ((d i : ℝ) + 1) *
          (∏ k ∈ Finset.Ioi i, ((d k : ℝ) + 1)))
      = (∏ j ∈ Finset.Iio i, ((d j : ℝ) + 1)) *
          ((∏ k ∈ Finset.Ioi i, (d k : ℝ) / ((d k : ℝ) + 1)) *
            (∏ k ∈ Finset.Ioi i, ((d k : ℝ) + 1))) *
          (((w (xs[i]) : ℝ) / ((d i : ℝ) + 1)) * ((d i : ℝ) + 1)) := by ring
    _ = (∏ j ∈ Finset.Iio i, ((d j : ℝ) + 1)) * (∏ k ∈ Finset.Ioi i, (d k : ℝ)) *
          (w (xs[i]) : ℝ) := by rw [hprod_num, div_mul_cancel₀ _ hdi]

private lemma pathTargetFun_eq_coeffProd_of_length (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) {t : ℕ} (ht : xs.length = t) (a : ℝ) :
    let d : Fin t → ℕ := fun i ↦ G.dist (xs[i.1]'(ht.symm ▸ i.2)) v
    pathTargetFun G v w xs a =
      (∏ i : Fin t, (d i : ℝ) / ((d i : ℝ) + 1)) * a +
        (∑ i : Fin t, coeffProd d i * (w (xs[i.1]'(ht.symm ▸ i.2)) : ℝ)) /
          ∏ i : Fin t, ((d i : ℝ) + 1) := by
  subst ht
  exact pathTargetFun_eq_coeffProd G v w xs a

private lemma list_take_drop_eq_map_finRange {m : ℕ} (s k : ℕ) (hlen : s + k ≤ m) :
    ((List.finRange m).drop s).take k =
      (List.finRange k).map fun i ↦
        (⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩ : Fin m) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_finRange, List.length_map]
    omega
  · intro idx h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange,
      List.getElem_map, Fin.cast_mk]

private lemma phiMax_le_of_shareOn_mem [Fintype V] {G : SimpleGraph V} (hG : Connected G)
    (v : V) (w : V → ℝ≥0) (T : SharingMove G) (hvT : v ∈ T.1) :
    phiMax G v (shareOn T.1 w) (shareOn T.1 w v : ℝ) ≤ phiMax G v w (w v : ℝ) := by
  classical
  set w' := shareOn T.1 w
  set m := Fintype.card V - 1
  let F : Finset V := T.finite.toFinset
  have hvF : v ∈ F := T.finite.mem_toFinset.mpr hvT
  by_cases hF_card1 : F.card ≤ 1
  · have hF_eq : F = {v} := by
      obtain ⟨x, hx⟩ :=
        Finset.card_eq_one.mp (le_antisymm hF_card1 (Finset.card_pos.mpr ⟨v, hvF⟩))
      rw [hx] at hvF ⊢
      exact Finset.singleton_inj.mpr (Finset.mem_singleton.mp hvF).symm
    have hT_eq : T.1 = {v} := by
      ext x
      rw [← T.finite.mem_toFinset]
      change x ∈ F ↔ x ∈ ({v} : Set V)
      rw [hF_eq]; simp
    have hw'_eq : w' = w := by
      simp only [w', hT_eq, shareOn_singleton]
    rw [hw'_eq]
  · push Not at hF_card1
    let S : Finset (OtherVerts V v) :=
      Finset.univ.filter fun u : OtherVerts V v ↦ u.1 ∈ T.1
    have hScard : S.card + 1 = F.card := by
      have hbij : S.card = (F.erase v).card := by
        refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
        · intro u hu
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_erase.mpr ⟨u.2, T.finite.mem_toFinset.mpr hu⟩
        · intro u₁ _ u₂ _ h
          exact Subtype.ext h
        · intro x hx
          obtain ⟨hxv, hxF⟩ := Finset.mem_erase.mp hx
          refine ⟨⟨x, hxv⟩, ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact T.finite.mem_toFinset.mp hxF
      rw [hbij, Finset.card_erase_add_one hvF]
    set t' := S.card
    have ht'_pos : 1 ≤ t' := by omega
    have hw'v : w' v = finsetWeight w F / (F.card : ℝ≥0) := by
      have hFT : (F : Set V) = T.1 := T.finite.coe_toFinset
      simp only [w', ← hFT]
      exact shareOn_coe_finset_apply_of_mem w hvF
    have hw'S : ∀ u ∈ S, w' u.1 = w' v := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hFT : (F : Set V) = T.1 := T.finite.coe_toFinset
      rw [hw'v]
      simp only [w', ← hFT]
      exact shareOn_coe_finset_apply_of_mem w (T.finite.mem_toFinset.mpr hu)
    let σ := sortedOtherEnum v w w' S
    have hmono' := sortedOtherEnum_monotone_w' v w w' S
    have ⟨hleft, hright⟩ := cutoffIndex_spec_of_monotone v w' (w' v : ℝ) σ hmono'
    obtain ⟨hlen, hblock⟩ := sortedOtherEnum_block_spec v w w' S (w' v) hw'S
    set s := (cutoffIndex v w' (w' v : ℝ)).1
    let ℓ' : Fin (m + 1) := ⟨s + t', Nat.lt_succ_of_le hlen⟩
    let blockIdx : List (Fin m) :=
      (List.finRange t').map fun i ↦
        ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩
    let block : List V := blockIdx.map fun j ↦ (σ j).1
    have hblock_get : ∀ i : Fin t',
        block[i.1]'(by simp [block, blockIdx]) =
          (σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩).1 := fun i ↦ by
      simp [block, blockIdx]
    have hblock_mem_S : ∀ i : Fin t',
        σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩ ∈ S :=
      fun i ↦ hblock.1 ⟨i.1, i.2⟩
    have hw'_eq_w_after : ∀ j : Fin m, s + t' ≤ j.1 → w' (σ j).1 = w (σ j).1 := by
      intro j hj
      have hnotS : σ j ∉ S := by
        rw [hblock.2.1 j]; omega
      have hnotT : (σ j).1 ∉ T.1 := fun h ↦ hnotS (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
      exact shareOn_apply_of_notMem w hnotT
    have hphi_w'_eq : phiMax G v w' (w' v : ℝ) = phiAt G v w σ ℓ' (w' v : ℝ) := by
      have h1 : phiMax G v w' (w' v : ℝ) = phiAt G v w' σ ℓ' (w' v : ℝ) := by
        refine phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ' ?_ ?_
        · intro j hj
          dsimp only [ℓ'] at hj
          by_cases hjs : j.1 < s
          · exact (hleft j hjs).le
          · have hjS : σ j ∈ S := (hblock.2.1 j).mpr ⟨by omega, hj⟩
            exact_mod_cast (hw'S (σ j) hjS).le
        · intro j hj
          dsimp only [ℓ'] at hj
          exact hright j (by omega)
      rw [h1]
      simp only [phiAt_def, enumSuffix_def]
      generalize (w' v : ℝ) = b
      suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, s + t' ≤ j.1) →
          pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
            pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
        h _ fun j hj ↦ by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
          subst hget
          simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
          dsimp only [ℓ']; omega
      intro l hl
      induction l generalizing b with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
          pathTargetFun_cons, pathTargetFun_singleton,
          hw'_eq_w_after j (hl j List.mem_cons_self)]
        exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    by_cases hw_le : (w' v : ℝ) ≤ (w v : ℝ)
    · calc
        phiMax G v w' (w' v : ℝ)
          = phiAt G v w σ ℓ' (w' v : ℝ) := hphi_w'_eq
        _ ≤ phiAt G v w σ ℓ' (w v : ℝ) := monotone_phiAt G v w σ ℓ' hw_le
        _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ' (w v : ℝ)
    · push Not at hw_le
      let sIdx : Fin (m + 1) := ⟨s, Nat.lt_succ_of_le (by omega)⟩
      have hsplit_s : enumSuffix σ sIdx = block ++ enumSuffix σ ℓ' := by
        have hd1 : (List.finRange m).drop s =
            ((List.finRange m).drop s).take t' ++ (List.finRange m).drop (s + t') := by
          have hdrop :
              ((List.finRange m).drop s).drop t' = (List.finRange m).drop (s + t') := by
            rw [List.drop_drop]
          rw [← hdrop]
          exact (List.take_append_drop t' ((List.finRange m).drop s)).symm
        rw [enumSuffix_def, enumSuffix_def]
        dsimp only [sIdx, ℓ']
        rw [hd1, list_take_drop_eq_map_finRange s t' hlen, List.map_append]
      let d : Fin t' → ℕ := fun i ↦ G.dist (block[i.1]'(by simp [block, blockIdx])) v
      let wvec : Fin t' → ℝ := fun i ↦ (w (block[i.1]'(by simp [block, blockIdx])) : ℝ)
      have hd_pos : ∀ i : Fin t', 1 ≤ d i := by
        intro i
        have hne : block[i.1]'(by simp [block, blockIdx]) ≠ v := by
          rw [hblock_get i]
          exact (σ ⟨s + i.1, _⟩).2
        have hd_ne : G.dist (block[i.1]'(by simp [block, blockIdx])) v ≠ 0 := fun h ↦
          hne ((hG.dist_eq_zero_iff).mp h)
        dsimp [d]
        omega
      have hd_int : IsIntInterval ((fun i : Fin t' ↦ (d i : ℤ)) '' Set.univ) := by
        have hint_T : IsIntInterval ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) :=
          isIntInterval_image_dist_of_isSharingSet v T.2
        have himg : ((fun i : Fin t' ↦ (d i : ℤ)) '' Set.univ) =
            ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) \ {0} := by
          ext z
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff,
            Set.mem_singleton_iff, d]
          constructor
          · rintro ⟨i, rfl⟩
            have hiS := hblock_mem_S i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
            rw [hblock_get i, SimpleGraph.dist_comm]
            refine ⟨⟨_, hiS, rfl⟩, ?_⟩
            have : 1 ≤ G.dist v
                (σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩).1 := by
              rw [SimpleGraph.dist_comm]
              have := hd_pos i
              dsimp [d] at this
              rwa [hblock_get i] at this
            omega
          · rintro ⟨⟨x, hxT, rfl⟩, hz0⟩
            have hxv : x ≠ v := fun h ↦ by subst h; simp at hz0
            let u : OtherVerts V v := ⟨x, hxv⟩
            have huS : u ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxT
            have hrange := (hblock.2.1 (σ.symm u)).mp (by rwa [σ.apply_symm_apply])
            have hk_lt : (σ.symm u).1 - s < t' := by omega
            refine ⟨⟨(σ.symm u).1 - s, hk_lt⟩, ?_⟩
            rw [hblock_get]
            have hidx_eq : (⟨s + ((σ.symm u).1 - s),
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt s) hlen⟩ : Fin m) = σ.symm u :=
              Fin.ext (Nat.add_sub_of_le hrange.1)
            rw [hidx_eq, σ.apply_symm_apply u, SimpleGraph.dist_comm]
        rw [himg]
        obtain ⟨a, b, hI⟩ := hint_T
        refine ⟨max a 1, b, ?_⟩
        ext z
        rw [Set.mem_sdiff, hI, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Icc]
        have ha0 : a = 0 := by
          have h0 : (0 : ℤ) ∈ Set.Icc a b := hI ▸ ⟨v, hvT, by simp⟩
          rw [Set.mem_Icc] at h0
          have ha_mem : a ∈ ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) := by
            rw [hI, Set.mem_Icc]
            exact ⟨le_rfl, h0.1.trans h0.2⟩
          obtain ⟨x, _, hx⟩ := ha_mem
          dsimp only at hx
          have hx0 : (0 : ℤ) ≤ (G.dist v x : ℤ) := Int.natCast_nonneg _
          omega
        rw [ha0, max_eq_right (by omega : (0 : ℤ) ≤ 1)]
        omega
      have hd1 : ∃ i : Fin t', d i = 1 := by
        let i₀ : Fin t' := ⟨0, ht'_pos⟩
        have h0_mem : (0 : ℤ) ∈ ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) :=
          ⟨v, hvT, by simp⟩
        have hd_i₀_mem : (d i₀ : ℤ) ∈ ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) := by
          have hiS := hblock_mem_S i₀
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          refine ⟨_, hiS, ?_⟩
          dsimp [d]; rw [hblock_get i₀, SimpleGraph.dist_comm]
        have hd_i₀_ge1 : 1 ≤ d i₀ := hd_pos i₀
        obtain ⟨a, b, hI⟩ := isIntInterval_image_dist_of_isSharingSet v T.2
        have h0_cc : (0 : ℤ) ∈ Set.Icc a b := hI ▸ h0_mem
        have hd0_cc : (d i₀ : ℤ) ∈ Set.Icc a b := hI ▸ hd_i₀_mem
        have h1_mem : (1 : ℤ) ∈ ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) := by
          rw [hI, Set.mem_Icc]
          rw [Set.mem_Icc] at h0_cc hd0_cc
          omega
        obtain ⟨x, hxT, hx1⟩ := h1_mem
        have hxv : x ≠ v := fun h ↦ by subst h; simp at hx1
        let u : OtherVerts V v := ⟨x, hxv⟩
        have huS : u ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxT
        have hrange := (hblock.2.1 (σ.symm u)).mp (by rwa [σ.apply_symm_apply])
        have hk_lt : (σ.symm u).1 - s < t' := by omega
        refine ⟨⟨(σ.symm u).1 - s, hk_lt⟩, ?_⟩
        dsimp [d]
        rw [hblock_get ⟨(σ.symm u).1 - s, hk_lt⟩]
        have hidx_eq : (⟨s + ((σ.symm u).1 - s),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt s) hlen⟩ : Fin m) = σ.symm u :=
          Fin.ext (Nat.add_sub_of_le hrange.1)
        rw [hidx_eq, σ.apply_symm_apply u, SimpleGraph.dist_comm]
        dsimp only at hx1
        exact_mod_cast hx1
      have hw_mono : Monotone wvec := by
        intro i₁ i₂ hi
        dsimp [wvec]
        rw [hblock_get i₁, hblock_get i₂]
        exact_mod_cast hblock.2.2 ⟨i₁.1, i₁.2⟩ ⟨i₂.1, i₂.2⟩ hi
      have hsum_wvec : ∑ i : Fin t', wvec i = (finsetWeight w F : ℝ) - (w v : ℝ) := by
        have hsum_S : ∑ u ∈ S, (w u.1 : ℝ) = ∑ i : Fin t', wvec i := by
          refine (Finset.sum_bij (fun (i : Fin t') _ ↦
              σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩)
            (fun i _ ↦ hblock_mem_S i)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := Fin.mk.inj (σ.injective h); omega))
            (fun u hu ↦ by
              have hrange := (hblock.2.1 (σ.symm u)).mp (by rwa [σ.apply_symm_apply])
              have hk_lt : (σ.symm u).1 - s < t' := by omega
              refine ⟨⟨(σ.symm u).1 - s, hk_lt⟩, Finset.mem_univ _, ?_⟩
              have hidx_eq : (⟨s + ((σ.symm u).1 - s),
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt s) hlen⟩ : Fin m) = σ.symm u :=
                Fin.ext (Nat.add_sub_of_le hrange.1)
              rw [hidx_eq, σ.apply_symm_apply u])
            (fun i _ ↦ by
              dsimp [wvec]; rw [hblock_get i])).symm
        rw [← hsum_S]
        have hsum_erase : (∑ u ∈ S, (w u.1 : ℝ)) = ∑ x ∈ F.erase v, (w x : ℝ) := by
          refine Finset.sum_bij (fun u _ ↦ u.1)
            (fun u hu ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.mem_erase.mpr ⟨u.2, T.finite.mem_toFinset.mpr hu⟩)
            (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
            (fun x hx ↦ by
              obtain ⟨hxv, hxF⟩ := Finset.mem_erase.mp hx
              refine ⟨⟨x, hxv⟩, ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact T.finite.mem_toFinset.mp hxF)
            (fun _ _ ↦ rfl)
        rw [hsum_erase, coe_finsetWeight w F,
          ← Finset.sum_erase_add F (fun x ↦ (w x : ℝ)) hvF]
        ring
      have hcheb := sum_coeffProd_mul_ge_of_isIntInterval ht'_pos d hd_int wvec hw_mono
      have hprod_le := prod_dist_div_one_add_le_inv ht'_pos d hd_pos hd1 hd_int
      have hblock_len : block.length = t' := by simp [block, blockIdx]
      have hf_block_eq := pathTargetFun_eq_coeffProd_of_length G v w block hblock_len (w v : ℝ)
      have hden_pos : (0 : ℝ) < ∏ i : Fin t', ((d i : ℝ) + 1) := prod_one_add_pos d
      have hnum_eq : (∏ j : Fin t', ((1 + d j : ℕ) : ℝ)) = ∏ i : Fin t', ((d i : ℝ) + 1) :=
        Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      have hnum_div : (∑ i : Fin t', coeffProd d i) / (∏ i : Fin t', ((d i : ℝ) + 1)) =
          1 - ∏ i : Fin t', (d i : ℝ) / ((d i : ℝ) + 1) := by
        rw [sum_coeffProd_eq, hnum_eq, sub_div, div_self hden_pos.ne', ← Finset.prod_div_distrib]
      have hw'v_real : (w' v : ℝ) =
          ((w v : ℝ) + ∑ i : Fin t', wvec i) / ((t' : ℝ) + 1) := by
        rw [hw'v, hsum_wvec]
        push_cast
        have hF_real : (F.card : ℝ) = (t' : ℝ) + 1 := by exact_mod_cast hScard.symm
        rw [hF_real]
        ring
      have ht'_real_pos : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast ht'_pos
      have hwv_lt_avg : (w v : ℝ) < (1 / (t' : ℝ)) * ∑ i : Fin t', wvec i := by
        rw [hw'v_real, lt_div_iff₀ (by positivity)] at hw_le
        rw [one_div_mul_eq_div, lt_div_iff₀ ht'_real_pos]
        linarith
      have hblock_ge : (w' v : ℝ) ≤ pathTargetFun G v w block (w v : ℝ) := by
        have hf_rew : pathTargetFun G v w block (w v : ℝ) =
            (∏ i : Fin t', (d i : ℝ) / ((d i : ℝ) + 1)) * (w v : ℝ) +
              (∑ i : Fin t', coeffProd d i * wvec i) / ∏ i : Fin t', ((d i : ℝ) + 1) := by
          dsimp only at hf_block_eq
          dsimp only [d, wvec]
          exact hf_block_eq
        rw [hf_rew]
        have hdiv_ge :
            ((∑ i : Fin t', coeffProd d i) * ((1 / (t' : ℝ)) * ∑ i : Fin t', wvec i)) /
              (∏ i : Fin t', ((d i : ℝ) + 1)) ≤
            (∑ i : Fin t', coeffProd d i * wvec i) / (∏ i : Fin t', ((d i : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hcheb hden_pos.le
        have hmul_div :
            ((∑ i : Fin t', coeffProd d i) * ((1 / (t' : ℝ)) * ∑ i : Fin t', wvec i)) /
              (∏ i : Fin t', ((d i : ℝ) + 1)) =
            ((∑ i : Fin t', coeffProd d i) / (∏ i : Fin t', ((d i : ℝ) + 1))) *
              ((1 / (t' : ℝ)) * ∑ i : Fin t', wvec i) := by ring
        rw [hmul_div, hnum_div] at hdiv_ge
        set p := ∏ i : Fin t', (d i : ℝ) / ((d i : ℝ) + 1)
        set avg := (1 / (t' : ℝ)) * ∑ i : Fin t', wvec i
        have hlin : (w' v : ℝ) ≤ p * (w v : ℝ) + (1 - p) * avg := by
          rw [hw'v_real]
          have havg_sum : ∑ i : Fin t', wvec i = (t' : ℝ) * avg := by
            dsimp [avg]; field_simp
          rw [havg_sum]
          have h1 : (w v : ℝ) ≤ avg := hwv_lt_avg.le
          have h2 : p ≤ 1 / ((t' : ℝ) + 1) := hprod_le
          have h3 : (1 / ((t' : ℝ) + 1)) * (w v : ℝ) + (1 - 1 / ((t' : ℝ) + 1)) * avg =
              ((w v : ℝ) + (t' : ℝ) * avg) / ((t' : ℝ) + 1) := by
            have ht1 : (t' : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring
          nlinarith
        linarith
      calc
        phiMax G v w' (w' v : ℝ)
          = phiAt G v w σ ℓ' (w' v : ℝ) := hphi_w'_eq
        _ ≤ phiAt G v w σ ℓ' (pathTargetFun G v w block (w v : ℝ)) :=
            monotone_phiAt G v w σ ℓ' hblock_ge
        _ = phiAt G v w σ sIdx (w v : ℝ) := by
            conv_rhs => rw [phiAt_def, hsplit_s, pathTargetFun_append]; rw [← phiAt_def]
        _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ sIdx (w v : ℝ)

private lemma phiMax_le_of_shareOn_notMem [Fintype V] {G : SimpleGraph V}
    (v : V) (w : V → ℝ≥0) (T : SharingMove G) (hvT : v ∉ T.1) :
    phiMax G v (shareOn T.1 w) (shareOn T.1 w v : ℝ) ≤ phiMax G v w (w v : ℝ) := by
  classical
  set w' := shareOn T.1 w
  set m := Fintype.card V - 1
  let F : Finset V := T.finite.toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := T.nonempty
    exact ⟨x₀, T.finite.mem_toFinset.mpr hx₀⟩
  have hw'v : w' v = w v := shareOn_apply_of_notMem w hvT
  let S : Finset (OtherVerts V v) :=
    Finset.univ.filter fun u : OtherVerts V v ↦ u.1 ∈ T.1
  have hScard : S.card = F.card := by
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact T.finite.mem_toFinset.mpr hu
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro x hx
      have hxT : x ∈ T.1 := T.finite.mem_toFinset.mp hx
      have hxv : x ≠ v := fun h ↦ hvT (h ▸ hxT)
      refine ⟨⟨x, hxv⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxT
  set t := S.card
  have ht_pos : 1 ≤ t := by
    have := Finset.card_pos.mpr hF_ne; omega
  let c : ℝ≥0 := finsetWeight w F / (F.card : ℝ≥0)
  have hw'S : ∀ u ∈ S, w' u.1 = c := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hFT : (F : Set V) = T.1 := T.finite.coe_toFinset
    simp only [w', ← hFT]
    exact shareOn_coe_finset_apply_of_mem w (T.finite.mem_toFinset.mpr hu)
  let σ := sortedOtherEnum v w w' S
  let ℓ := cutoffIndex v w' (w' v : ℝ)
  have hmono' := sortedOtherEnum_monotone_w' v w w' S
  have ⟨hleft, hright⟩ := cutoffIndex_spec_of_monotone v w' (w' v : ℝ) σ hmono'
  obtain ⟨hlen, hblock⟩ := sortedOtherEnum_block_spec v w w' S c hw'S
  set s := (cutoffIndex v w' (c : ℝ)).1
  have hw'_eq_w_off : ∀ j : Fin m, j.1 < s ∨ s + t ≤ j.1 → w' (σ j).1 = w (σ j).1 := by
    intro j hj
    have hnotS : σ j ∉ S := by
      rw [hblock.2.1 j]; omega
    have hnotT : (σ j).1 ∉ T.1 := fun h ↦ hnotS (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
    exact shareOn_apply_of_notMem w hnotT
  by_cases hℓ_le_s : ℓ.1 ≤ s
  · -- ℓ ≤ s: split enumSuffix σ ℓ into pre ++ block ++ suf
    let blockIdx : List (Fin m) :=
      (List.finRange t).map fun i ↦
        ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩
    let block : List V := blockIdx.map fun j ↦ (σ j).1
    set pre := (((List.finRange m).drop ℓ.1).take (s - ℓ.1)).map (fun j ↦ (σ j).1)
    set suf := ((List.finRange m).drop (s + t)).map (fun j ↦ (σ j).1)
    have hsplit_ℓ : enumSuffix σ ℓ = pre ++ block ++ suf := by
      have h1 : (List.finRange m).drop ℓ.1 =
          ((List.finRange m).drop ℓ.1).take (s - ℓ.1) ++ (List.finRange m).drop s := by
        have hdrop :
            ((List.finRange m).drop ℓ.1).drop (s - ℓ.1) = (List.finRange m).drop s := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hdrop]
        exact (List.take_append_drop (s - ℓ.1) ((List.finRange m).drop ℓ.1)).symm
      have h2 : (List.finRange m).drop s =
          ((List.finRange m).drop s).take t ++ (List.finRange m).drop (s + t) := by
        have hdrop : ((List.finRange m).drop s).drop t = (List.finRange m).drop (s + t) := by
          rw [List.drop_drop]
        rw [← hdrop]
        exact (List.take_append_drop t ((List.finRange m).drop s)).symm
      rw [enumSuffix_def]
      conv_lhs => rw [h1, h2, list_take_drop_eq_map_finRange s t hlen]
      simp only [pre, block, blockIdx, suf, List.map_append, List.append_assoc]
    have hpre_eq : pathTargetFun G v w' pre (w v : ℝ) = pathTargetFun G v w pre (w v : ℝ) := by
      simp only [pre]
      generalize (w v : ℝ) = b
      suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, j.1 < s) →
          pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
            pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
        h _ fun j hj ↦ by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
          simp only [List.length_take, List.length_drop, List.length_finRange] at hidx
          have : idx < s - ℓ.1 := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
          subst hget
          simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
          omega
      intro l hl
      induction l generalizing b with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
          pathTargetFun_cons, pathTargetFun_singleton,
          hw'_eq_w_off j (Or.inl (hl j List.mem_cons_self))]
        exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    have hsuf_eq : ∀ b : ℝ, pathTargetFun G v w' suf b = pathTargetFun G v w suf b := by
      intro b
      simp only [suf]
      suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, s + t ≤ j.1) →
          pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
            pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
        h _ fun j hj ↦ by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
          subst hget
          simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
          omega
      intro l hl
      induction l generalizing b with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
          pathTargetFun_cons, pathTargetFun_singleton,
          hw'_eq_w_off j (Or.inr (hl j List.mem_cons_self))]
        exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    have hblock_get : ∀ i : Fin t,
        block[i.1]'(by simp [block, blockIdx]) =
          (σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩).1 := fun i ↦ by
      simp [block, blockIdx]
    have hblock_mem_S : ∀ i : Fin t,
        σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩ ∈ S :=
      fun i ↦ hblock.1 ⟨i.1, i.2⟩
    let d : Fin t → ℕ := fun i ↦ G.dist (block[i.1]'(by simp [block, blockIdx])) v
    let wvec : Fin t → ℝ := fun i ↦ (w (block[i.1]'(by simp [block, blockIdx])) : ℝ)
    have hd_int : IsIntInterval ((fun i : Fin t ↦ (d i : ℤ)) '' Set.univ) := by
      have hint_T : IsIntInterval ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) :=
        isIntInterval_image_dist_of_isSharingSet v T.2
      have himg : ((fun i : Fin t ↦ (d i : ℤ)) '' Set.univ) =
          ((fun x : V ↦ (G.dist v x : ℤ)) '' T.1) := by
        ext z
        simp only [Set.mem_image, Set.mem_univ, true_and, d]
        constructor
        · rintro ⟨i, rfl⟩
          have hiS := hblock_mem_S i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          rw [hblock_get i, SimpleGraph.dist_comm]
          exact ⟨_, hiS, rfl⟩
        · rintro ⟨x, hxT, rfl⟩
          have hxv : x ≠ v := fun h ↦ hvT (h ▸ hxT)
          let u : OtherVerts V v := ⟨x, hxv⟩
          have huS : u ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxT
          have hrange := (hblock.2.1 (σ.symm u)).mp (by rwa [σ.apply_symm_apply])
          have hk_lt : (σ.symm u).1 - s < t := by omega
          refine ⟨⟨(σ.symm u).1 - s, hk_lt⟩, ?_⟩
          rw [hblock_get]
          have hidx_eq : (⟨s + ((σ.symm u).1 - s),
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt s) hlen⟩ : Fin m) = σ.symm u :=
            Fin.ext (Nat.add_sub_of_le hrange.1)
          rw [hidx_eq, σ.apply_symm_apply u, SimpleGraph.dist_comm]
      rw [himg]; exact hint_T
    have hw_mono : Monotone wvec := by
      intro i₁ i₂ hi
      dsimp [wvec]
      rw [hblock_get i₁, hblock_get i₂]
      exact_mod_cast hblock.2.2 ⟨i₁.1, i₁.2⟩ ⟨i₂.1, i₂.2⟩ hi
    have hsum_wvec : ∑ i : Fin t, wvec i = (finsetWeight w F : ℝ) := by
      have hsum_S : ∑ u ∈ S, (w u.1 : ℝ) = ∑ i : Fin t, wvec i := by
        refine (Finset.sum_bij (fun (i : Fin t) _ ↦
            σ ⟨s + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 s) hlen⟩)
          (fun i _ ↦ hblock_mem_S i)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := Fin.mk.inj (σ.injective h); omega))
          (fun u hu ↦ by
            have hrange := (hblock.2.1 (σ.symm u)).mp (by rwa [σ.apply_symm_apply])
            have hk_lt : (σ.symm u).1 - s < t := by omega
            refine ⟨⟨(σ.symm u).1 - s, hk_lt⟩, Finset.mem_univ _, ?_⟩
            have hidx_eq : (⟨s + ((σ.symm u).1 - s),
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt s) hlen⟩ : Fin m) = σ.symm u :=
              Fin.ext (Nat.add_sub_of_le hrange.1)
            rw [hidx_eq, σ.apply_symm_apply u])
          (fun i _ ↦ by
            dsimp [wvec]; rw [hblock_get i])).symm
      rw [← hsum_S, coe_finsetWeight]
      refine Finset.sum_bij (fun u _ ↦ u.1)
        (fun u hu ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact T.finite.mem_toFinset.mpr hu)
        (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
        (fun x hx ↦ by
          have hxT := T.finite.mem_toFinset.mp hx
          have hxv : x ≠ v := fun h ↦ hvT (h ▸ hxT)
          refine ⟨⟨x, hxv⟩, ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxT)
        (fun _ _ ↦ rfl)
    have hw'_block_val : ∀ i : Fin t,
        (w' (block[i.1]'(by simp [block, blockIdx])) : ℝ) =
          (1 / (t : ℝ)) * ∑ j : Fin t, wvec j := by
      intro i
      rw [hblock_get i, hw'S _ (hblock_mem_S i), hsum_wvec]
      dsimp [c]
      push_cast
      have htF : (t : ℝ) = (F.card : ℝ) := by exact_mod_cast hScard
      rw [← htF]
      ring
    have hcheb := sum_coeffProd_mul_ge_of_isIntInterval ht_pos d hd_int wvec hw_mono
    have hblock_len : block.length = t := by simp [block, blockIdx]
    have hblock_le :
        pathTargetFun G v w' block (pathTargetFun G v w pre (w v : ℝ)) ≤
        pathTargetFun G v w block (pathTargetFun G v w pre (w v : ℝ)) := by
      have hw'_rew :
          pathTargetFun G v w' block (pathTargetFun G v w pre (w v : ℝ)) =
          (∏ i : Fin t, (d i : ℝ) / ((d i : ℝ) + 1)) * (pathTargetFun G v w pre (w v : ℝ)) +
            ((∑ i : Fin t, coeffProd d i) * ((1 / (t : ℝ)) * ∑ j : Fin t, wvec j)) /
              ∏ i : Fin t, ((d i : ℝ) + 1) := by
        have h1 := pathTargetFun_eq_coeffProd_of_length G v w' block hblock_len
          (pathTargetFun G v w pre (w v : ℝ))
        dsimp only at h1
        rw [h1]
        dsimp only [d]
        congr 1
        refine congrArg (· / ∏ i : Fin t, ((d i : ℝ) + 1)) ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw'_block_val i]
      have hw_rew :
          pathTargetFun G v w block (pathTargetFun G v w pre (w v : ℝ)) =
          (∏ i : Fin t, (d i : ℝ) / ((d i : ℝ) + 1)) * (pathTargetFun G v w pre (w v : ℝ)) +
            (∑ i : Fin t, coeffProd d i * wvec i) / ∏ i : Fin t, ((d i : ℝ) + 1) := by
        have h2 := pathTargetFun_eq_coeffProd_of_length G v w block hblock_len
          (pathTargetFun G v w pre (w v : ℝ))
        dsimp only at h2
        dsimp only [d, wvec]
        exact h2
      rw [hw'_rew, hw_rew]
      gcongr
    calc
      phiMax G v w' (w' v : ℝ)
        = phiAt G v w' σ ℓ (w' v : ℝ) :=
          phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ
            (fun j hj ↦ (hleft j hj).le) (fun j hj ↦ hright j hj)
      _ = pathTargetFun G v w' (enumSuffix σ ℓ) (w v : ℝ) := by rw [phiAt_def, hw'v]
      _ = pathTargetFun G v w' suf
            (pathTargetFun G v w' block (pathTargetFun G v w' pre (w v : ℝ))) := by
          rw [hsplit_ℓ, pathTargetFun_append, pathTargetFun_append]
      _ = pathTargetFun G v w suf
            (pathTargetFun G v w' block (pathTargetFun G v w pre (w v : ℝ))) := by
          rw [hpre_eq, hsuf_eq]
      _ ≤ pathTargetFun G v w suf
            (pathTargetFun G v w block (pathTargetFun G v w pre (w v : ℝ))) :=
          monotone_pathTargetFun G v w suf hblock_le
      _ = pathTargetFun G v w (enumSuffix σ ℓ) (w v : ℝ) := by
          rw [hsplit_ℓ, pathTargetFun_append, pathTargetFun_append]
      _ = phiAt G v w σ ℓ (w v : ℝ) := rfl
      _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ (w v : ℝ)
  · -- s < ℓ: since w' is constant on S, we must have s + t ≤ ℓ
    push Not at hℓ_le_s
    have hst_le_ℓ : s + t ≤ ℓ.1 := by
      have hs_lt_m : s < m := lt_of_lt_of_le (Nat.lt_add_of_pos_right ht_pos) hlen
      have hlt_s : (w' (σ ⟨s, hs_lt_m⟩).1 : ℝ) < (w' v : ℝ) := hleft ⟨s, hs_lt_m⟩ hℓ_le_s
      have hcs : w' (σ ⟨s, hs_lt_m⟩).1 = c := hw'S _ (hblock.1 ⟨0, ht_pos⟩)
      by_contra hnot
      push Not at hnot
      have hℓ_lt_m : ℓ.1 < m := lt_of_lt_of_le hnot hlen
      have hmem_ℓ : σ ⟨ℓ.1, hℓ_lt_m⟩ ∈ S :=
        (hblock.2.1 ⟨ℓ.1, hℓ_lt_m⟩).mpr ⟨hℓ_le_s.le, hnot⟩
      have hcℓ : w' (σ ⟨ℓ.1, hℓ_lt_m⟩).1 = c := hw'S _ hmem_ℓ
      have hge : (w' v : ℝ) ≤ (w' (σ ⟨ℓ.1, hℓ_lt_m⟩).1 : ℝ) := hright ⟨ℓ.1, hℓ_lt_m⟩ le_rfl
      rw [hcs] at hlt_s
      rw [hcℓ] at hge
      linarith
    have hphi_eq : phiAt G v w' σ ℓ (w v : ℝ) = phiAt G v w σ ℓ (w v : ℝ) := by
      simp only [phiAt_def, enumSuffix_def]
      generalize (w v : ℝ) = b
      suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, s + t ≤ j.1) →
          pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
            pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
        h _ fun j hj ↦ by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
          subst hget
          simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
          omega
      intro l hl
      induction l generalizing b with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
          pathTargetFun_cons, pathTargetFun_singleton,
          hw'_eq_w_off j (Or.inr (hl j List.mem_cons_self))]
        exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    calc
      phiMax G v w' (w' v : ℝ)
        = phiAt G v w' σ ℓ (w' v : ℝ) :=
          phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ
            (fun j hj ↦ (hleft j hj).le) (fun j hj ↦ hright j hj)
      _ = phiAt G v w' σ ℓ (w v : ℝ) := by rw [hw'v]
      _ = phiAt G v w σ ℓ (w v : ℝ) := hphi_eq
      _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ (w v : ℝ)

/-- General sharing-move contraction (`\label{lem:strongphi}`, `lines 1277–1364`): on a finite
connected graph `G`, if `w'` is obtained from `w` by a single general sharing move on a finite
nonempty connected vertex set `T`, then $\phi_{w'}(w'(v)) \le \phi_w(w(v))$. -/
theorem phiMax_le_of_isSharingStep [Fintype V] {G : SimpleGraph V} (hG : Connected G)
    (v : V) {w w' : V → ℝ≥0} (hstep : IsSharingStep G w w') :
    phiMax G v w' (w' v : ℝ) ≤ phiMax G v w (w v : ℝ) := by
  classical
  rcases hstep with ⟨T, rfl⟩
  by_cases hvT : v ∈ T.1
  · exact phiMax_le_of_shareOn_mem hG v w T hvT
  · exact phiMax_le_of_shareOn_notMem v w T hvT

/-! ### 3. Direct Limit-Free Proof of `\label{prop:main2}` -/

/-- Direct limit-free multiple-source upper bound (`\label{prop:main2}`, `line 1367`): on a finite
connected graph `G`, $w^*(v) \le \phi_w(w(v))$ follows directly by induction on general sharing
moves via `phiMax_le_of_isSharingStep`, without reducing to edge moves or
taking limits. -/
theorem maxWeight_le_phiMax_direct [Fintype V] {G : SimpleGraph V} (hG : Connected G)
    (w : V → ℝ≥0) (v : V) :
    maxWeight G w v ≤ phiMax G v w (w v : ℝ) := by
  classical
  have hbdd := bddAbove_eval_shareReachableSet_of_finite G w v
  rw [maxWeight_def, csSup_le_iff hbdd ((shareReachableSet_nonempty G w).image _)]
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_shareReachableSet_iff, isShareReachable_iff_reflTransGen] at hu
  suffices hphi : phiMax G v u (u v : ℝ) ≤ phiMax G v w (w v : ℝ) by
    have h_last : phiAt G v u (sortedOtherEnum v u u ∅)
        (Fin.last (Fintype.card V - 1)) (u v : ℝ) = (u v : ℝ) := phiAt_last _ _ _ _ _
    calc
      (u v : ℝ) = phiAt G v u (sortedOtherEnum v u u ∅)
          (Fin.last (Fintype.card V - 1)) (u v : ℝ) := h_last.symm
      _ ≤ phiMax G v u (u v : ℝ) := phiAt_le_phiMax G v u _ _ _
      _ ≤ phiMax G v w (w v : ℝ) := hphi
  induction hu with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (phiMax_le_of_isSharingStep hG v hstep).trans ih

end AppendixB

end Papers.arxiv_2405_15353
