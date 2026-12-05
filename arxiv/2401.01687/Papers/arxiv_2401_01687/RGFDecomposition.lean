module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v1),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.PeakStats

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Canonical First-Occurrence RGF Decomposition $\pi = \pi' k \omega$

Formalizes the canonical decomposition $\pi = \pi' k \omega$ of a restricted growth word
`w : Fin n → Fin (k + 1)` at the first occurrence of its largest letter `Fin.last k` (`main.tex`,
lines 109–120 and 213–226), together with the exact peak-count concatenation laws across the
boundary letter `Fin.last k`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open scoped Finset

/-! ### 1. Concatenation `concatRGF` and bijection `rgfSplitEquiv` -/

/-- Concatenation $\pi = \pi' k \omega$ of `w' : Fin n₁ → Fin k` (via `Fin.castSucc`), the maximum
letter `Fin.last k`, and `ω : Fin n₂ → Fin (k + 1)`. -/
def concatRGF {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k) (ω : Fin n₂ → Fin (k + 1))
    (i : Fin (n₁ + 1 + n₂)) : Fin (k + 1) :=
  if h₁ : i.val < n₁ then (w' ⟨i.val, h₁⟩).castSucc
  else if _ : i.val = n₁ then Fin.last k
  else ω ⟨i.val - (n₁ + 1), by have := i.isLt; omega⟩

/-- Definitional unfolding of `concatRGF`. -/
theorem concatRGF_def {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k) (ω : Fin n₂ → Fin (k + 1))
    (i : Fin (n₁ + 1 + n₂)) :
    concatRGF w' ω i =
      if h₁ : i.val < n₁ then (w' ⟨i.val, h₁⟩).castSucc
      else if _ : i.val = n₁ then Fin.last k
      else ω ⟨i.val - (n₁ + 1), by have := i.isLt; omega⟩ := rfl

@[simp, grind =] theorem concatRGF_of_lt {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) {i : Fin (n₁ + 1 + n₂)} (hi : i.val < n₁) :
    concatRGF w' ω i = (w' ⟨i.val, hi⟩).castSucc := by simp [concatRGF, hi]

@[simp, grind =] theorem concatRGF_mid {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) : concatRGF w' ω ⟨n₁, by omega⟩ = Fin.last k := by simp [concatRGF]

@[simp, grind =] theorem concatRGF_of_gt {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) {i : Fin (n₁ + 1 + n₂)} (hi : n₁ < i.val) :
    concatRGF w' ω i = ω ⟨i.val - (n₁ + 1), by have := i.isLt; omega⟩ := by
  have h1 : ¬ i.val < n₁ := by omega
  have h2 : ¬ i.val = n₁ := by omega
  simp [concatRGF, h1, h2]

@[simp, grind =] theorem concatRGF_right {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) (j : Fin n₂) :
    concatRGF w' ω ⟨n₁ + 1 + j.val, by omega⟩ = ω j := by
  rw [concatRGF_of_gt w' ω (show n₁ < (⟨n₁ + 1 + j.val, by omega⟩ : Fin _).val by dsimp; omega)]
  congr 1
  ext
  dsimp
  omega

/-- `concatRGF w' ω` is an RGF iff `w'` is an RGF, unconditionally for all `n₁, n₂, k : ℕ`. -/
@[simp, grind =] theorem isRestrictedGrowth_concatRGF_iff {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) : IsRestrictedGrowth (concatRGF w' ω) ↔ IsRestrictedGrowth w' := by
  refine ⟨fun hW ↦ ⟨fun a' ↦ ?_, fun i' a' ha' ↦ ?_⟩, fun hw' ↦ ⟨fun a ↦ ?_, fun i a ha ↦ ?_⟩⟩
  · obtain ⟨j, hj_lt, hj_eq⟩ := hW.2 ⟨n₁, by omega⟩ a'.castSucc
      (by rw [concatRGF_mid]; exact Fin.castSucc_lt_last a')
    have hj_lt' : j.val < n₁ := hj_lt
    rw [concatRGF_of_lt w' ω hj_lt'] at hj_eq
    exact ⟨⟨j.val, hj_lt'⟩, Fin.castSucc_inj.mp hj_eq⟩
  · obtain ⟨j, hj_lt, hj_eq⟩ := hW.2 ⟨i'.val, by omega⟩ a'.castSucc
      (by rw [concatRGF_of_lt w' ω i'.isLt]; exact Fin.castSucc_lt_castSucc_iff.mpr ha')
    have hj_lt' : j.val < n₁ := Nat.lt_trans hj_lt i'.isLt
    rw [concatRGF_of_lt w' ω hj_lt'] at hj_eq
    exact ⟨⟨j.val, hj_lt'⟩, hj_lt, Fin.castSucc_inj.mp hj_eq⟩
  · rcases (Fin.le_last a).eq_or_lt with rfl | hlt
    · exact ⟨⟨n₁, by omega⟩, concatRGF_mid w' ω⟩
    · obtain ⟨j, hj⟩ := hw'.1 ⟨a.val, hlt⟩
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      rw [concatRGF_of_lt w' ω j.isLt, hj]
      rfl
  · by_cases hi : i.val < n₁
    · rw [concatRGF_of_lt w' ω hi] at ha
      obtain ⟨j, hj_lt, hj_eq⟩ := hw'.2 ⟨i.val, hi⟩ ⟨a.val, Nat.lt_trans ha (w' _).isLt⟩ ha
      refine ⟨⟨j.val, by omega⟩, hj_lt, ?_⟩
      rw [concatRGF_of_lt w' ω j.isLt, hj_eq]
      rfl
    · obtain ⟨j, hj_eq⟩ := hw'.1 ⟨a.val, Nat.lt_of_lt_of_le ha (Fin.le_last _)⟩
      refine ⟨⟨j.val, by omega⟩, by change j.val < i.val; omega, ?_⟩
      rw [concatRGF_of_lt w' ω j.isLt, hj_eq]
      rfl

/-- Reindexing the domain of a word along `h : n = m` preserves `IsRestrictedGrowth`. -/
theorem isRestrictedGrowth_comp_cast {n m k : ℕ} (h : n = m) (w : Fin m → Fin k) :
    IsRestrictedGrowth (fun i : Fin n ↦ w (i.cast h)) ↔ IsRestrictedGrowth w := by
  subst h
  rfl

/-- Reconstructing an RGF `w` from its prefix before `firstOcc hw (Fin.last k)` and its suffix. -/
theorem concatRGF_firstOcc_reconstruct {n k : ℕ} {w : Fin n → Fin (k + 1)}
    (hw : IsRestrictedGrowth w) :
    let m := firstOcc hw (Fin.last k)
    let w' : Fin m.val → Fin k := fun i ↦
      ⟨(w ⟨i.val, i.isLt.trans m.isLt⟩).val, lt_of_lt_firstOcc hw (Fin.mk_lt_mk.mpr i.isLt)⟩
    let ω : Fin (n - 1 - m.val) → Fin (k + 1) := fun j ↦ w ⟨m.val + 1 + j.val, by omega⟩
    (fun i : Fin n ↦ concatRGF w' ω (i.cast (by omega))) = w := by
  intro m w' ω
  funext i
  rcases lt_trichotomy i.val m.val with hlt | heq | hgt
  · change concatRGF w' ω ⟨i.val, by omega⟩ = w i
    rw [concatRGF_of_lt w' ω hlt]
    rfl
  · obtain rfl : i = m := Fin.ext heq
    change concatRGF w' ω ⟨m.val, by omega⟩ = w m
    rw [concatRGF_mid]
    exact (apply_firstOcc hw (Fin.last k)).symm
  · change concatRGF w' ω ⟨i.val, by omega⟩ = w i
    rw [concatRGF_of_gt w' ω (show m.val < (⟨i.val, by omega⟩ : Fin _).val from hgt)]
    dsimp only [ω]
    congr 1
    ext
    dsimp only
    omega

private lemma rgf_split_heq {n k : ℕ} {m₀ m : Fin n} (hm : m₀ = m) (W : Fin n → Fin (k + 1))
    (p₀ : {w' : Fin m₀.val → Fin k // IsRestrictedGrowth w'} ×
      (Fin (n - 1 - m₀.val) → Fin (k + 1)))
    (p : {w' : Fin m.val → Fin k // IsRestrictedGrowth w'} ×
      (Fin (n - 1 - m.val) → Fin (k + 1)))
    (h1 : ∀ i : Fin m₀.val, (p₀.1.1 i).val = (W ⟨i.val, i.isLt.trans m₀.isLt⟩).val)
    (h1' : ∀ i : Fin m.val, (p.1.1 i).val = (W ⟨i.val, i.isLt.trans m.isLt⟩).val)
    (h2 : ∀ j : Fin (n - 1 - m₀.val), p₀.2 j = W ⟨m₀.val + 1 + j.val, by omega⟩)
    (h2' : ∀ j : Fin (n - 1 - m.val), p.2 j = W ⟨m.val + 1 + j.val, by omega⟩) :
    HEq p₀ p := by
  subst hm
  exact heq_of_eq (Prod.ext
    (Subtype.ext (funext fun i ↦ Fin.ext ((h1 i).trans (h1' i).symm)))
    (funext fun j ↦ (h2 j).trans (h2' j).symm))

/-- Canonical first-occurrence decomposition $\pi = \pi' k \omega$ of restricted growth functions:
every RGF `w : Fin n → Fin (k + 1)` splits uniquely at `m = firstOcc hw (Fin.last k)` into an RGF
prefix `w' : Fin m.val → Fin k` and a suffix `ω : Fin (n - 1 - m.val) → Fin (k + 1)`. -/
def rgfSplitEquiv (n k : ℕ) :
    {w : Fin n → Fin (k + 1) // IsRestrictedGrowth w} ≃
      Σ m : Fin n,
        {w' : Fin m.val → Fin k // IsRestrictedGrowth w'} ×
          (Fin (n - 1 - m.val) → Fin (k + 1)) where
  toFun := fun x ↦
    let m : Fin n := firstOcc x.2 (Fin.last k)
    let w' : Fin m.val → Fin k := fun i ↦
      ⟨(x.1 ⟨i.val, i.isLt.trans m.isLt⟩).val, lt_of_lt_firstOcc x.2 (Fin.mk_lt_mk.mpr i.isLt)⟩
    let ω : Fin (n - 1 - m.val) → Fin (k + 1) := fun j ↦ x.1 ⟨m.val + 1 + j.val, by omega⟩
    ⟨m, ⟨⟨w', (isRestrictedGrowth_concatRGF_iff w' ω).mp
      ((isRestrictedGrowth_comp_cast (n := n) (by omega) (concatRGF w' ω)).mp
        (by rw [concatRGF_firstOcc_reconstruct x.2]; exact x.2))⟩, ω⟩⟩
  invFun := fun p ↦
    ⟨fun i : Fin n ↦ concatRGF p.2.1.1 p.2.2 (i.cast (by omega)),
      (isRestrictedGrowth_comp_cast (n := n) (by omega) (concatRGF p.2.1.1 p.2.2)).mpr
        ((isRestrictedGrowth_concatRGF_iff p.2.1.1 p.2.2).mpr p.2.1.2)⟩
  left_inv := fun x ↦ Subtype.ext (concatRGF_firstOcc_reconstruct x.2)
  right_inv := by
    rintro ⟨m, ⟨w', hw'⟩, ω⟩
    let W : Fin n → Fin (k + 1) := fun i ↦ concatRGF w' ω (i.cast (by omega))
    let hW : IsRestrictedGrowth W :=
      (isRestrictedGrowth_comp_cast (n := n) (by omega) (concatRGF w' ω)).mpr
        ((isRestrictedGrowth_concatRGF_iff w' ω).mpr hw')
    have hm_eq : firstOcc hW (Fin.last k) = m := by
      refine le_antisymm (firstOcc_le_of_eq hW ?_) ?_
      · change concatRGF w' ω ⟨m.val, by omega⟩ = Fin.last k
        exact concatRGF_mid w' ω
      · by_contra hlt
        push Not at hlt
        have hval := apply_firstOcc hW (Fin.last k)
        dsimp only [W] at hval
        rw [concatRGF_of_lt w' ω hlt] at hval
        exact (Fin.castSucc_lt_last _).ne hval
    refine Sigma.ext hm_eq (rgf_split_heq hm_eq W _ _
      (fun _ ↦ rfl) (fun i ↦ ?_) (fun _ ↦ rfl) (fun j ↦ ?_))
    · change (w' i).val = (concatRGF w' ω ⟨i.val, by omega⟩).val
      rw [concatRGF_of_lt w' ω i.isLt]
      rfl
    · change ω j = concatRGF w' ω ⟨m.val + 1 + j.val, by omega⟩
      exact (concatRGF_right w' ω j).symm

/-- Summing over `rgfFinset n (k + 1)` decomposes over `m : Fin n`, `w' ∈ rgfFinset m.val k`, and
`ω : Fin (n - 1 - m.val) → Fin (k + 1)`. -/
theorem sum_rgfFinset_succ (n k : ℕ) {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Fin (k + 1)) → M) :
    ∑ w ∈ rgfFinset n (k + 1), f w =
      ∑ m : Fin n, ∑ w' ∈ rgfFinset m.val k,
        ∑ ω : Fin (n - 1 - m.val) → Fin (k + 1),
          f (fun i ↦ concatRGF w' ω (i.cast (by omega))) := by
  have hL : ∑ w ∈ rgfFinset n (k + 1), f w =
      ∑ x : {w : Fin n → Fin (k + 1) // IsRestrictedGrowth w}, f x.1 :=
    Finset.sum_bij (fun w hw ↦ ⟨w, mem_rgfFinset.mp hw⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, mem_rgfFinset.mpr y.2, rfl⟩) (fun _ _ ↦ rfl)
  rw [hL, ← Equiv.sum_comp (rgfSplitEquiv n k).symm (fun x ↦ f x.1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  symm
  exact Finset.sum_bij (fun w hw ↦ ⟨w, mem_rgfFinset.mp hw⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun y _ ↦ ⟨y.1, mem_rgfFinset.mpr y.2, rfl⟩) (fun _ _ ↦ rfl)

/-! ### 2. Peak-count concatenation laws across `concatRGF` -/

private lemma concatRGF_add_right {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k) (ω : Fin n₂ → Fin (k + 1))
    {i j : ℕ} (hij : i = n₁ + 1 + j) (hi : i < n₁ + 1 + n₂) (hj : j < n₂) :
    concatRGF w' ω ⟨i, hi⟩ = ω ⟨j, hj⟩ := by
  have heq : (⟨i, hi⟩ : Fin (n₁ + 1 + n₂)) = ⟨n₁ + 1 + j, by omega⟩ := Fin.ext hij
  rw [heq]
  exact concatRGF_right w' ω ⟨j, hj⟩

private lemma count_flanked_peaks_concatRGF {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) (R : Fin (k + 1) → Fin (k + 1) → Prop) [DecidableRel R] :
    #((Finset.range (n₁ + 1 + n₂ - 2)).filter fun i ↦
        ∃ hi : i + 2 < n₁ + 1 + n₂,
          concatRGF w' ω ⟨i, by omega⟩ < concatRGF w' ω ⟨i + 1, by omega⟩ ∧
          concatRGF w' ω ⟨i + 2, hi⟩ < concatRGF w' ω ⟨i + 1, by omega⟩ ∧
          R (concatRGF w' ω ⟨i, by omega⟩) (concatRGF w' ω ⟨i + 2, hi⟩)) =
      #((Finset.range (n₁ - 2)).filter fun i ↦
          ∃ hi : i + 2 < n₁, w' ⟨i, by omega⟩ < w' ⟨i + 1, by omega⟩ ∧
            w' ⟨i + 2, hi⟩ < w' ⟨i + 1, by omega⟩ ∧
            R (w' ⟨i, by omega⟩).castSucc (w' ⟨i + 2, hi⟩).castSucc) +
        #((Finset.range (n₂ - 2)).filter fun j ↦
          ∃ hj : j + 2 < n₂, ω ⟨j, by omega⟩ < ω ⟨j + 1, by omega⟩ ∧
            ω ⟨j + 2, hj⟩ < ω ⟨j + 1, by omega⟩ ∧ R (ω ⟨j, by omega⟩) (ω ⟨j + 2, hj⟩)) +
        if h : 1 ≤ n₁ ∧ 1 ≤ n₂ then
          if ω ⟨0, h.2⟩ < Fin.last k ∧ R (w' ⟨n₁ - 1, by omega⟩).castSucc (ω ⟨0, h.2⟩)
          then 1 else 0
        else 0 := by
  classical
  let Q₁ := fun i : ℕ ↦ ∃ hi : i + 2 < n₁, w' ⟨i, by omega⟩ < w' ⟨i + 1, by omega⟩ ∧
    w' ⟨i + 2, hi⟩ < w' ⟨i + 1, by omega⟩ ∧
    R (w' ⟨i, by omega⟩).castSucc (w' ⟨i + 2, hi⟩).castSucc
  let Q₃ := fun j : ℕ ↦ ∃ hj : j + 2 < n₂, ω ⟨j, by omega⟩ < ω ⟨j + 1, by omega⟩ ∧
    ω ⟨j + 2, hj⟩ < ω ⟨j + 1, by omega⟩ ∧ R (ω ⟨j, by omega⟩) (ω ⟨j + 2, hj⟩)
  let J : Prop := ∃ h : 1 ≤ n₁ ∧ 1 ≤ n₂,
    ω ⟨0, h.2⟩ < Fin.last k ∧ R (w' ⟨n₁ - 1, by omega⟩).castSucc (ω ⟨0, h.2⟩)
  let S₁ : Finset ℕ := (Finset.range (n₁ - 2)).filter Q₁
  let S₃ : Finset ℕ := ((Finset.range (n₂ - 2)).filter Q₃).image (fun j ↦ n₁ + 1 + j)
  let S₂ : Finset ℕ := if J then {n₁ - 1} else ∅
  have hdisj₁₃ : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun i hi₁ hi₃ ↦ by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi₃
    omega
  have hdisj₁₂ : Disjoint (S₁ ∪ S₃) S₂ := Finset.disjoint_left.mpr fun i hiu hi₂ ↦ by
    dsimp only [S₂] at hi₂
    split_ifs at hi₂
    · obtain rfl := Finset.mem_singleton.mp hi₂
      rcases Finset.mem_union.mp hiu with hi₁ | hi₃
      · obtain ⟨hi, -⟩ := (Finset.mem_filter.mp hi₁).2
        omega
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi₃
        omega
    · exact Finset.notMem_empty i hi₂
  have hunion : ((Finset.range (n₁ + 1 + n₂ - 2)).filter fun i ↦
      ∃ hi : i + 2 < n₁ + 1 + n₂,
        concatRGF w' ω ⟨i, by omega⟩ < concatRGF w' ω ⟨i + 1, by omega⟩ ∧
        concatRGF w' ω ⟨i + 2, hi⟩ < concatRGF w' ω ⟨i + 1, by omega⟩ ∧
        R (concatRGF w' ω ⟨i, by omega⟩) (concatRGF w' ω ⟨i + 2, hi⟩)) = (S₁ ∪ S₃) ∪ S₂ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, S₁, S₃, S₂,
      Finset.mem_image]
    constructor
    · rintro ⟨_, hi, h1, h2, h3⟩
      by_cases hc1 : i + 2 < n₁
      · left
        left
        rw [concatRGF_of_lt w' ω (by dsimp; omega),
          concatRGF_of_lt w' ω (by dsimp; omega)] at h1 h2 h3
        exact ⟨by omega, hc1, Fin.castSucc_lt_castSucc_iff.mp h1,
          Fin.castSucc_lt_castSucc_iff.mp h2, h3⟩
      · by_cases hc2 : i + 2 = n₁
        · have hm : (⟨i + 2, hi⟩ : Fin (n₁ + 1 + n₂)) = ⟨n₁, by omega⟩ := Fin.ext hc2
          rw [hm, concatRGF_mid] at h2
          exact absurd h2 (not_lt_of_ge (Fin.le_last _))
        · by_cases hc3 : i + 1 = n₁
          · right
            have hn : 1 ≤ n₁ ∧ 1 ≤ n₂ := ⟨by omega, by omega⟩
            have hm : (⟨i + 1, by omega⟩ : Fin (n₁ + 1 + n₂)) = ⟨n₁, by omega⟩ := Fin.ext hc3
            have hl : (⟨i, by omega⟩ : Fin n₁) = ⟨n₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm, concatRGF_mid, concatRGF_add_right w' ω (by omega) hi hn.2] at h2
            rw [concatRGF_of_lt w' ω (by dsimp; omega),
              concatRGF_add_right w' ω (by omega) hi hn.2, hl] at h3
            have hJ : J := ⟨hn, h2, h3⟩
            simp only [hJ, ↓reduceIte, Finset.mem_singleton]
            omega
          · by_cases hc4 : i = n₁
            · subst hc4
              rw [concatRGF_mid] at h1
              exact absurd h1 (not_lt_of_ge (Fin.le_last _))
            · left
              right
              have hj2 : (i - (n₁ + 1)) + 2 < n₂ := by omega
              rw [concatRGF_add_right w' ω (j := i - (n₁ + 1)) (by omega) _ (by omega),
                concatRGF_add_right w' ω (j := i - (n₁ + 1) + 1) (by omega) _ (by omega)] at h1
              rw [concatRGF_add_right w' ω (j := i - (n₁ + 1) + 2) (by omega) hi hj2,
                concatRGF_add_right w' ω (j := i - (n₁ + 1) + 1) (by omega) _ (by omega)] at h2
              rw [concatRGF_add_right w' ω (j := i - (n₁ + 1)) (by omega) _ (by omega),
                concatRGF_add_right w' ω (j := i - (n₁ + 1) + 2) (by omega) hi hj2] at h3
              exact ⟨i - (n₁ + 1), ⟨by omega, hj2, h1, h2, h3⟩, by omega⟩
    · rintro ((⟨_, hc1, h1, h2, h3⟩ | ⟨j, ⟨_, hj, h1, h2, h3⟩, rfl⟩) | hi₂)
      · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [concatRGF_of_lt w' ω (by dsimp; omega), concatRGF_of_lt w' ω (by dsimp; omega)]
          exact Fin.castSucc_lt_castSucc_iff.mpr h1
        · rw [concatRGF_of_lt w' ω (by dsimp; omega), concatRGF_of_lt w' ω (by dsimp; omega)]
          exact Fin.castSucc_lt_castSucc_iff.mpr h2
        · rw [concatRGF_of_lt w' ω (by dsimp; omega), concatRGF_of_lt w' ω (by dsimp; omega)]
          exact h3
      · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [concatRGF_add_right w' ω (j := j) rfl _ (by omega),
            concatRGF_add_right w' ω (j := j + 1) (by omega) _ (by omega)]
          exact h1
        · rw [concatRGF_add_right w' ω (j := j + 2) (by omega) _ hj,
            concatRGF_add_right w' ω (j := j + 1) (by omega) _ (by omega)]
          exact h2
        · rw [concatRGF_add_right w' ω (j := j) rfl _ (by omega),
            concatRGF_add_right w' ω (j := j + 2) (by omega) _ hj]
          exact h3
      · split_ifs at hi₂ with hJ
        · obtain ⟨hn, hlt_last, hR⟩ := hJ
          obtain rfl := Finset.mem_singleton.mp hi₂
          have hm : (⟨n₁ - 1 + 1, by omega⟩ : Fin (n₁ + 1 + n₂)) = ⟨n₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · rw [hm, concatRGF_mid, concatRGF_of_lt w' ω (by dsimp; omega)]
            exact Fin.castSucc_lt_last _
          · rw [hm, concatRGF_mid, concatRGF_add_right w' ω (j := 0) (by omega) _ hn.2]
            exact hlt_last
          · rw [concatRGF_of_lt w' ω (by dsimp; omega),
              concatRGF_add_right w' ω (j := 0) (by omega) _ hn.2]
            exact hR
        · exact absurd hi₂ (Finset.notMem_empty i)
  have hinj₃ : Function.Injective (fun j : ℕ ↦ n₁ + 1 + j) := fun _ _ h ↦ by
    dsimp at h
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj₁₂, Finset.card_union_of_disjoint hdisj₁₃,
    Finset.card_image_of_injective _ hinj₃]
  congr 1
  dsimp only [S₂]
  by_cases hn : 1 ≤ n₁ ∧ 1 ≤ n₂
  · simp only [hn]
    by_cases hcond : ω ⟨0, hn.2⟩ < Fin.last k ∧ R (w' ⟨n₁ - 1, by omega⟩).castSucc (ω ⟨0, hn.2⟩)
    · have hJ : J := ⟨hn, hcond⟩
      simp [hJ, hcond]
    · have hnJ : ¬ J := fun ⟨_, hc⟩ ↦ hcond hc
      simp [hnJ, hcond]
  · have hnJ : ¬ J := fun ⟨hn', _⟩ ↦ hn hn'
    simp [hn, hnJ]

/-- Exact additive behavior of symmetric peaks on $\pi = \pi' k \omega$. -/
theorem wordSymPeakCount_concatRGF {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) :
    wordSymPeakCount (concatRGF w' ω) =
      wordSymPeakCount w' + wordSymPeakCount ω +
        if h : 1 ≤ n₁ ∧ 1 ≤ n₂ then
          if ω ⟨0, h.2⟩ = (w' ⟨n₁ - 1, by omega⟩).castSucc then 1 else 0
        else 0 := by
  have h := count_flanked_peaks_concatRGF w' ω (· = ·)
  simp only [Fin.castSucc_inj] at h
  refine Eq.trans h ?_
  congr 1
  by_cases hn : 1 ≤ n₁ ∧ 1 ≤ n₂
  · simp only [hn]
    have hiff : (ω ⟨0, hn.2⟩ < Fin.last k ∧ (w' ⟨n₁ - 1, by omega⟩).castSucc = ω ⟨0, hn.2⟩) ↔
        ω ⟨0, hn.2⟩ = (w' ⟨n₁ - 1, by omega⟩).castSucc :=
      ⟨fun ⟨_, heq⟩ ↦ heq.symm, fun heq ↦ ⟨heq ▸ Fin.castSucc_lt_last _, heq.symm⟩⟩
    simp [hiff]
  · simp [hn]

/-- Exact additive behavior of non-symmetric peaks on $\pi = \pi' k \omega$. -/
theorem wordNonSymPeakCount_concatRGF {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) :
    wordNonSymPeakCount (concatRGF w' ω) =
      wordNonSymPeakCount w' + wordNonSymPeakCount ω +
        if h : 1 ≤ n₁ ∧ 1 ≤ n₂ then
          if ω ⟨0, h.2⟩ < Fin.last k ∧
              ω ⟨0, h.2⟩ ≠ (w' ⟨n₁ - 1, by omega⟩).castSucc then 1 else 0
        else 0 := by
  have h := count_flanked_peaks_concatRGF w' ω (· ≠ ·)
  simp only [ne_eq, Fin.castSucc_inj] at h
  refine Eq.trans h ?_
  congr 1
  by_cases hn : 1 ≤ n₁ ∧ 1 ≤ n₂
  · simp only [hn, ne_eq, eq_comm]
  · simp [hn]

/-- Exact additive behavior of total peaks on $\pi = \pi' k \omega$. -/
theorem wordPeakCount_concatRGF {n₁ n₂ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin n₂ → Fin (k + 1)) :
    wordPeakCount (concatRGF w' ω) =
      wordPeakCount w' + wordPeakCount ω +
        if h : 1 ≤ n₁ ∧ 1 ≤ n₂ then if ω ⟨0, h.2⟩ < Fin.last k then 1 else 0 else 0 := by
  rw [wordPeakCount_eq_add, wordPeakCount_eq_add, wordPeakCount_eq_add,
    wordSymPeakCount_concatRGF, wordNonSymPeakCount_concatRGF]
  by_cases hn : 1 ≤ n₁ ∧ 1 ≤ n₂
  · simp only [hn]
    by_cases hlt : ω ⟨0, hn.2⟩ < Fin.last k
    · by_cases heq : ω ⟨0, hn.2⟩ = (w' ⟨n₁ - 1, by omega⟩).castSucc
      · simp [heq]
        omega
      · simp [hlt, heq]
        omega
    · have hne : ω ⟨0, hn.2⟩ ≠ (w' ⟨n₁ - 1, by omega⟩).castSucc :=
        fun heq ↦ hlt (heq ▸ Fin.castSucc_lt_last _)
      simp [hlt, hne]
      omega
  · simp [hn]
    omega

@[simp, grind =] theorem wordSymPeakCount_concatRGF_empty {n₁ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin 0 → Fin (k + 1)) : wordSymPeakCount (concatRGF w' ω) = wordSymPeakCount w' := by
  rw [wordSymPeakCount_concatRGF]
  have h0 : wordSymPeakCount ω = 0 := by simp [wordSymPeakCount_def]
  simp [h0]

@[simp, grind =] theorem wordNonSymPeakCount_concatRGF_empty {n₁ k : ℕ} (w' : Fin n₁ → Fin k)
    (ω : Fin 0 → Fin (k + 1)) :
    wordNonSymPeakCount (concatRGF w' ω) = wordNonSymPeakCount w' := by
  rw [wordNonSymPeakCount_concatRGF]
  have h0 : wordNonSymPeakCount ω = 0 := by simp [wordNonSymPeakCount_def]
  simp [h0]

/-- Specialization of `wordSymPeakCount_concatRGF` when both `w'` and `ω` are nonempty. -/
theorem wordSymPeakCount_concatRGF_succ {m r k : ℕ} (w' : Fin (m + 1) → Fin k)
    (ω : Fin (r + 1) → Fin (k + 1)) :
    wordSymPeakCount (concatRGF w' ω) =
      wordSymPeakCount w' + wordSymPeakCount ω +
        if ω 0 = (w' (Fin.last m)).castSucc then 1 else 0 := by
  have hn : 1 ≤ m + 1 ∧ 1 ≤ r + 1 := ⟨Nat.succ_pos m, Nat.succ_pos r⟩
  simp only [wordSymPeakCount_concatRGF, hn]
  rfl

/-- Specialization of `wordNonSymPeakCount_concatRGF` when both `w'` and `ω` are nonempty. -/
theorem wordNonSymPeakCount_concatRGF_succ {m r k : ℕ} (w' : Fin (m + 1) → Fin k)
    (ω : Fin (r + 1) → Fin (k + 1)) :
    wordNonSymPeakCount (concatRGF w' ω) =
      wordNonSymPeakCount w' + wordNonSymPeakCount ω +
        if ω 0 < Fin.last k ∧ ω 0 ≠ (w' (Fin.last m)).castSucc then 1 else 0 := by
  have hn : 1 ≤ m + 1 ∧ 1 ≤ r + 1 := ⟨Nat.succ_pos m, Nat.succ_pos r⟩
  simp only [wordNonSymPeakCount_concatRGF, hn]
  rfl

/-- Reindexing a word along `h : n = m` preserves `wordSymPeakCount`. -/
@[simp] theorem wordSymPeakCount_comp_cast {n m : ℕ} {α : Type*} [LinearOrder α]
    (h : n = m) (w : Fin m → α) :
    wordSymPeakCount (fun i : Fin n ↦ w (i.cast h)) = wordSymPeakCount w := by
  subst h
  rfl

/-- Reindexing a word along `h : n = m` preserves `wordNonSymPeakCount`. -/
@[simp] theorem wordNonSymPeakCount_comp_cast {n m : ℕ} {α : Type*} [LinearOrder α]
    (h : n = m) (w : Fin m → α) :
    wordNonSymPeakCount (fun i : Fin n ↦ w (i.cast h)) = wordNonSymPeakCount w := by
  subst h
  rfl

end Papers.arxiv_2401_01687
