module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Basic
import Mathlib.Tactic.FinCases

/-!
# Endhered twists and engendered symmetries

This module formalizes Section 2.2 of Biane, Hampikian, Kirgizov, and Nurligareev
(`arXiv:2404.18802`): left and right endhered twists of perfect matchings, their action on
endhered patterns (complement and reverse), and the resulting symmetry of joint and univariate
pattern distributions.

Given a perfect matching `μ` on `Fin (2 * n)`, every vertex is either a starting point (`x < μ x`)
or an ending point (`μ x < x`). The *left endhered twist* `leftTwist μ` reverses every maximal
contiguous run of starting points while leaving ending points fixed, and the *right endhered
twist* `rightTwist μ` reverses every maximal contiguous run of ending points while leaving
starting points fixed.

## Main declarations

* `Papers.arxiv_2404_18802.runRevPerm`: the involution on `Fin N` reversing every maximal
  contiguous run of points satisfying a decidable predicate `P : Fin N → Prop`.
* `Papers.arxiv_2404_18802.leftTwist`, `Papers.arxiv_2404_18802.rightTwist`:
  left and right endhered twists on `TauCeti.PerfectMatching (Fin (2 * n))`.
* `Papers.arxiv_2404_18802.permComplement`, `Papers.arxiv_2404_18802.permReverse`:
  complement and reverse of a permutation on `Fin p`, matching `leftTwist` and `rightTwist` on
  `ofPerm π` (Observation 2.3).
* `Papers.arxiv_2404_18802.jointPatternDist_eq_of_permComplement`,
  `Papers.arxiv_2404_18802.jointPatternDist_eq_of_permReverse`,
  `Papers.arxiv_2404_18802.patternDist_eq_of_permComplement`,
  `Papers.arxiv_2404_18802.patternDist_eq_of_permReverse`:
  Lemma 2.4.
* `Papers.arxiv_2404_18802.jointPatternDist_patternId_patternRev`,
  `Papers.arxiv_2404_18802.jointPatternDist_pattern21_pattern12`,
  `Papers.arxiv_2404_18802.patternDist_pattern21_eq_pattern12`:
  Corollary 2.6.
* `Papers.arxiv_2404_18802.patternDist_size3_class1`,
  `Papers.arxiv_2404_18802.patternDist_size3_class2`:
  the two equidistribution classes of size-3 patterns (`{321, 123}` and `{132, 213, 231, 312}`).

## Source correspondence

* Definition 2.2: `leftTwist`, `rightTwist`
* Observation 2.3: `leftTwist_ofPerm`, `rightTwist_ofPerm`,
  and explicit size-3 examples
* Lemma 2.4: `jointPatternDist_eq_of_permComplement`,
  `jointPatternDist_eq_of_permReverse`
* Corollary 2.6: `jointPatternDist_patternId_patternRev`,
  `jointPatternDist_pattern21_pattern12`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18802

section RunReversal

private def runStartAux {N : ℕ} (P : Fin N → Prop) [DecidablePred P] : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if h : 0 < k ∧ k - 1 < N then
      if P ⟨k - 1, h.2⟩ then runStartAux P fuel (k - 1) else k
    else k

private def runEndAux {N : ℕ} (P : Fin N → Prop) [DecidablePred P] : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if h : k + 1 < N then
      if P ⟨k + 1, h⟩ then runEndAux P fuel (k + 1) else k
    else k

/-- Left endpoint of the maximal contiguous `P`-run containing `x` (equals `x.1` if `¬ P x`). -/
def runStart {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) : ℕ :=
  if P x then runStartAux P x.1 x.1 else x.1

/-- Right endpoint of the maximal contiguous `P`-run containing `x` (equals `x.1` if `¬ P x`). -/
def runEnd {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) : ℕ :=
  if P x then runEndAux P (N - 1 - x.1) x.1 else x.1

private theorem runStartAux_spec {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    ∀ fuel k : ℕ, k ≤ fuel → (hk : k < N) → P ⟨k, hk⟩ →
      runStartAux P fuel k ≤ k ∧
      (∀ t : ℕ, runStartAux P fuel k ≤ t → (htk : t ≤ k) → P ⟨t, by omega⟩) ∧
      (0 < runStartAux P fuel k →
        ∀ hN : runStartAux P fuel k - 1 < N, ¬ P ⟨runStartAux P fuel k - 1, hN⟩)
  | 0, k, hle, hk, hPk => by
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨le_rfl, fun t ht1 ht2 ↦ ?_, fun h0 _ ↦ by simp [runStartAux] at h0⟩
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [runStartAux] using hPk
  | fuel + 1, k, hle, hk, hPk => by
    by_cases hcond : 0 < k ∧ k - 1 < N
    · by_cases hPprev : P ⟨k - 1, hcond.2⟩
      · have hstep : runStartAux P (fuel + 1) k = runStartAux P fuel (k - 1) := by
          simp [runStartAux, hcond, hPprev]
        have ih := runStartAux_spec P fuel (k - 1) (by omega) hcond.2 hPprev
        refine ⟨by rw [hstep]; omega, fun t ht1 ht2 ↦ ?_, fun h0 hN ↦ ?_⟩
        · by_cases htk : t = k
          · subst htk; exact hPk
          · exact ih.2.1 t (hstep ▸ ht1) (by omega)
        · have h0' : 0 < runStartAux P fuel (k - 1) := hstep ▸ h0
          have hN' : runStartAux P fuel (k - 1) - 1 < N := hstep ▸ hN
          have hfin : (⟨runStartAux P (fuel + 1) k - 1, hN⟩ : Fin N) =
              ⟨runStartAux P fuel (k - 1) - 1, hN'⟩ := Fin.ext (by simp [hstep])
          rw [hfin]
          exact ih.2.2 h0' hN'
      · have hstep : runStartAux P (fuel + 1) k = k := by
          simp [runStartAux, hcond, hPprev]
        refine ⟨by rw [hstep], fun t ht1 ht2 ↦ ?_, fun _ hN ↦ ?_⟩
        · have htk : t = k := by rw [hstep] at ht1; omega
          subst htk; exact hPk
        · have hfin : (⟨runStartAux P (fuel + 1) k - 1, hN⟩ : Fin N) =
              ⟨k - 1, hcond.2⟩ := Fin.ext (by simp [hstep])
          rw [hfin]; exact hPprev
    · have hstep : runStartAux P (fuel + 1) k = k := by
        simp [runStartAux, hcond]
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨by rw [hstep], fun t ht1 ht2 ↦ ?_, fun h0 _ ↦ by rw [hstep] at h0; omega⟩
      have ht0 : t = 0 := by omega
      subst ht0
      exact hPk

private theorem runEndAux_spec {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    ∀ fuel k : ℕ, N - 1 - k ≤ fuel → (hk : k < N) → P ⟨k, hk⟩ →
      k ≤ runEndAux P fuel k ∧ runEndAux P fuel k < N ∧
      (∀ t : ℕ, k ≤ t → t ≤ runEndAux P fuel k → ∀ ht : t < N, P ⟨t, ht⟩) ∧
      (∀ hN' : runEndAux P fuel k + 1 < N, ¬ P ⟨runEndAux P fuel k + 1, hN'⟩)
  | 0, k, hle, hk, hPk => by
    have hstep : runEndAux P 0 k = k := rfl
    refine ⟨by rw [hstep], by rw [hstep]; exact hk, fun t ht1 ht2 ht ↦ ?_,
      fun hN' ↦ by rw [hstep] at hN'; omega⟩
    have htk : t = k := by rw [hstep] at ht2; omega
    subst htk
    exact hPk
  | fuel + 1, k, hle, hk, hPk => by
    by_cases hcond : k + 1 < N
    · by_cases hPnext : P ⟨k + 1, hcond⟩
      · have hstep : runEndAux P (fuel + 1) k = runEndAux P fuel (k + 1) := by
          simp [runEndAux, hcond, hPnext]
        have ih := runEndAux_spec P fuel (k + 1) (by omega) hcond hPnext
        refine ⟨by rw [hstep]; omega, by rw [hstep]; exact ih.2.1, fun t ht1 ht2 ht ↦ ?_,
          fun hN' ↦ ?_⟩
        · by_cases htk : t = k
          · subst htk; exact hPk
          · exact ih.2.2.1 t (by omega) (hstep ▸ ht2) ht
        · have hN'' : runEndAux P fuel (k + 1) + 1 < N := hstep ▸ hN'
          have hfin : (⟨runEndAux P (fuel + 1) k + 1, hN'⟩ : Fin N) =
              ⟨runEndAux P fuel (k + 1) + 1, hN''⟩ := Fin.ext (by simp [hstep])
          rw [hfin]
          exact ih.2.2.2 hN''
      · have hstep : runEndAux P (fuel + 1) k = k := by
          simp [runEndAux, hcond, hPnext]
        refine ⟨by rw [hstep], by rw [hstep]; exact hk, fun t ht1 ht2 ht ↦ ?_, fun hN' ↦ ?_⟩
        · have htk : t = k := by rw [hstep] at ht2; omega
          subst htk; exact hPk
        · have hfin : (⟨runEndAux P (fuel + 1) k + 1, hN'⟩ : Fin N) =
              ⟨k + 1, hcond⟩ := Fin.ext (by simp [hstep])
          rw [hfin]; exact hPnext
    · have hstep : runEndAux P (fuel + 1) k = k := by
        simp [runEndAux, hcond]
      refine ⟨by rw [hstep], by rw [hstep]; exact hk, fun t ht1 ht2 ht ↦ ?_,
        fun hN' ↦ by rw [hstep] at hN'; omega⟩
      have htk : t = k := by rw [hstep] at ht2; omega
      subst htk
      exact hPk

/-- Characterization of `runStart P x` when `P x` holds. -/
theorem runStart_spec {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N} (hx : P x) :
    runStart P x ≤ x.1 ∧
    (∀ t : ℕ, runStart P x ≤ t → (htx : t ≤ x.1) → P ⟨t, by omega⟩) ∧
    (0 < runStart P x → ∀ hN : runStart P x - 1 < N, ¬ P ⟨runStart P x - 1, hN⟩) := by
  have hst : runStart P x = runStartAux P x.1 x.1 := by simp [runStart, hx]
  have hspec := runStartAux_spec P x.1 x.1 le_rfl x.2 hx
  refine ⟨hst ▸ hspec.1, fun t ht1 ht2 ↦ hspec.2.1 t (hst ▸ ht1) ht2, fun h0 hN ↦ ?_⟩
  have h0' : 0 < runStartAux P x.1 x.1 := hst ▸ h0
  have hN' : runStartAux P x.1 x.1 - 1 < N := hst ▸ hN
  have hfin : (⟨runStart P x - 1, hN⟩ : Fin N) = ⟨runStartAux P x.1 x.1 - 1, hN'⟩ :=
    Fin.ext (by simp [hst])
  rw [hfin]
  exact hspec.2.2 h0' hN'

/-- Characterization of `runEnd P x` when `P x` holds. -/
theorem runEnd_spec {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N} (hx : P x) :
    x.1 ≤ runEnd P x ∧ runEnd P x < N ∧
    (∀ t : ℕ, x.1 ≤ t → t ≤ runEnd P x → ∀ ht : t < N, P ⟨t, ht⟩) ∧
    (∀ hN' : runEnd P x + 1 < N, ¬ P ⟨runEnd P x + 1, hN'⟩) := by
  have hed : runEnd P x = runEndAux P (N - 1 - x.1) x.1 := by simp [runEnd, hx]
  have hspec := runEndAux_spec P (N - 1 - x.1) x.1 le_rfl x.2 hx
  refine ⟨hed ▸ hspec.1, hed ▸ hspec.2.1, fun t ht1 ht2 ht ↦ hspec.2.2.1 t ht1 (hed ▸ ht2) ht,
    fun hN' ↦ ?_⟩
  have hN'' : runEndAux P (N - 1 - x.1) x.1 + 1 < N := hed ▸ hN'
  have hfin : (⟨runEnd P x + 1, hN'⟩ : Fin N) = ⟨runEndAux P (N - 1 - x.1) x.1 + 1, hN''⟩ :=
    Fin.ext (by simp [hed])
  rw [hfin]
  exact hspec.2.2.2 hN''

/-- Every point inside the run `[runStart P x, runEnd P x]` satisfies `P` when `P x` holds. -/
theorem pred_of_mem_run {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N} (hx : P x)
    {t : ℕ} (ht1 : runStart P x ≤ t) (ht2 : t ≤ runEnd P x) :
    P ⟨t, by have := (runEnd_spec P hx).2.1; omega⟩ := by
  have hs := runStart_spec P hx
  have he := runEnd_spec P hx
  by_cases htx : t ≤ x.1
  · exact hs.2.1 t ht1 htx
  · exact he.2.2.1 t (by omega) ht2 (by omega)

/-- Any point `y` inside the run of `x` has the same `runStart`. -/
theorem runStart_eq_of_mem_run {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x y : Fin N}
    (hx : P x) (hy1 : runStart P x ≤ y.1) (hy2 : y.1 ≤ runEnd P x) :
    runStart P y = runStart P x := by
  have hPy : P y := by
    have := pred_of_mem_run P hx hy1 hy2
    exact (show (⟨y.1, by have := (runEnd_spec P hx).2.1; omega⟩ : Fin N) = y from Fin.ext rfl) ▸
      this
  have hsx := runStart_spec P hx
  have hsy := runStart_spec P hPy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < runStart P x := by omega
    have hnotP := hsx.2.2 hpos (by omega)
    have hP : P ⟨runStart P x - 1, by omega⟩ := hsy.2.1 (runStart P x - 1) (by omega) (by omega)
    exact hnotP hP
  · have hpos : 0 < runStart P y := by omega
    have hnotP := hsy.2.2 hpos (by omega)
    have hP : P ⟨runStart P y - 1, by omega⟩ :=
      pred_of_mem_run P hx (by omega) (by omega)
    exact hnotP hP

/-- Any point `y` inside the run of `x` has the same `runEnd`. -/
theorem runEnd_eq_of_mem_run {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x y : Fin N}
    (hx : P x) (hy1 : runStart P x ≤ y.1) (hy2 : y.1 ≤ runEnd P x) :
    runEnd P y = runEnd P x := by
  have hPy : P y := by
    have := pred_of_mem_run P hx hy1 hy2
    exact (show (⟨y.1, by have := (runEnd_spec P hx).2.1; omega⟩ : Fin N) = y from Fin.ext rfl) ▸
      this
  have hex := runEnd_spec P hx
  have hey := runEnd_spec P hPy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hN : runEnd P y + 1 < N := by omega
    have hnotP := hey.2.2.2 hN
    have hP : P ⟨runEnd P y + 1, hN⟩ := pred_of_mem_run P hx (by omega) (by omega)
    exact hnotP hP
  · have hN : runEnd P x + 1 < N := by omega
    have hnotP := hex.2.2.2 hN
    have hP : P ⟨runEnd P x + 1, hN⟩ := hey.2.2.1 (runEnd P x + 1) (by omega) (by omega) hN
    exact hnotP hP

private def runRevFun {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) : Fin N :=
  if h : P x then
    ⟨runStart P x + runEnd P x - x.1, by
      have hs := (runStart_spec P h).1
      have he := (runEnd_spec P h).2.1
      omega⟩
  else x

private theorem runRevFun_of_not {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N}
    (hx : ¬ P x) : runRevFun P x = x := by
  simp [runRevFun, hx]

private theorem runRevFun_val_of_pred {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N}
    (hx : P x) : (runRevFun P x).1 = runStart P x + runEnd P x - x.1 := by
  simp [runRevFun, hx]

private theorem runRevFun_pred_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) :
    P (runRevFun P x) ↔ P x := by
  by_cases hx : P x
  · simp only [hx, iff_true]
    have hs := (runStart_spec P hx).1
    have he := (runEnd_spec P hx).1
    have heN := (runEnd_spec P hx).2.1
    have hval := runRevFun_val_of_pred P hx
    have hP := pred_of_mem_run P hx (t := (runRevFun P x).1) (by omega) (by omega)
    exact (show (⟨(runRevFun P x).1, by omega⟩ : Fin N) = runRevFun P x from Fin.ext rfl) ▸ hP
  · rw [runRevFun_of_not P hx]

private theorem runRevFun_involutive {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    Function.Involutive (runRevFun P) := fun x ↦ by
  by_cases hx : P x
  · have hy : P (runRevFun P x) := (runRevFun_pred_iff P x).mpr hx
    have hs := (runStart_spec P hx).1
    have he := (runEnd_spec P hx).1
    have hval := runRevFun_val_of_pred P hx
    have hstart : runStart P (runRevFun P x) = runStart P x :=
      runStart_eq_of_mem_run P hx (by omega) (by omega)
    have hend : runEnd P (runRevFun P x) = runEnd P x :=
      runEnd_eq_of_mem_run P hx (by omega) (by omega)
    apply Fin.ext
    rw [runRevFun_val_of_pred P hy, hstart, hend, hval]
    omega
  · rw [runRevFun_of_not P hx, runRevFun_of_not P hx]

/-- The permutation on `Fin N` reversing every maximal contiguous run of elements satisfying `P`
and fixing all elements not satisfying `P`. -/
def runRevPerm {N : ℕ} (P : Fin N → Prop) [DecidablePred P] : Equiv.Perm (Fin N) :=
  (runRevFun_involutive P).toPerm _

/-- `runRevPerm P` is an involution. -/
@[simp]
theorem runRevPerm_apply_apply {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) :
    runRevPerm P (runRevPerm P x) = x :=
  runRevFun_involutive P x

/-- The inverse of `runRevPerm P` is itself. -/
@[simp]
theorem runRevPerm_inv {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (runRevPerm P)⁻¹ = runRevPerm P := by
  ext x
  exact congrArg Fin.val <| (runRevPerm P).injective
    ((runRevPerm P).apply_symm_apply x |>.trans (runRevPerm_apply_apply P x).symm)

/-- `runRevPerm P` fixes every element not satisfying `P`. -/
theorem runRevPerm_of_not {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N}
    (hx : ¬ P x) : runRevPerm P x = x :=
  runRevFun_of_not P hx

/-- `runRevPerm P` evaluates to `runStart P x + runEnd P x - x` on elements satisfying `P`. -/
theorem runRevPerm_val_of_pred {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x : Fin N}
    (hx : P x) : (runRevPerm P x).1 = runStart P x + runEnd P x - x.1 :=
  runRevFun_val_of_pred P hx

/-- `runRevPerm P` preserves membership in `P`. -/
theorem pred_runRevPerm_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (x : Fin N) :
    P (runRevPerm P x) ↔ P x :=
  runRevFun_pred_iff P x

/-- `runRevPerm P` preserves the order between any two points in distinct runs or with opposite
values of `P`; in particular, if `x < y` and `¬ P x` or `¬ P y`, then
`runRevPerm P x < runRevPerm P y`. -/
theorem runRevPerm_lt_of_not_both {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {x y : Fin N}
    (hxy : x < y) (hnot : ¬ (P x ∧ P y)) : runRevPerm P x < runRevPerm P y := by
  rw [Fin.lt_def] at hxy ⊢
  by_cases hx : P x
  · have hy : ¬ P y := fun hy ↦ hnot ⟨hx, hy⟩
    rw [runRevPerm_val_of_pred P hx, runRevPerm_of_not P hy]
    have hs := (runStart_spec P hx).1
    have he := runEnd_spec P hx
    have hley : runEnd P x < y.1 := by
      by_contra hge
      push Not at hge
      have hPy := he.2.2.1 y.1 (by omega) (by omega) y.2
      exact hy ((show (⟨y.1, y.2⟩ : Fin N) = y from Fin.ext rfl) ▸ hPy)
    omega
  · by_cases hy : P y
    · rw [runRevPerm_of_not P hx, runRevPerm_val_of_pred P hy]
      have hs := runStart_spec P hy
      have he := (runEnd_spec P hy).1
      have hxlt : x.1 < runStart P y := by
        by_contra hge
        push Not at hge
        have hPx := hs.2.1 x.1 (by omega) (by omega)
        exact hx ((show (⟨x.1, by omega⟩ : Fin N) = x from Fin.ext rfl) ▸ hPx)
      omega
    · rw [runRevPerm_of_not P hx, runRevPerm_of_not P hy]
      exact hxy

/-- On a contiguous block `[a, a + p - 1]` of points all satisfying `P`, `runRevPerm P` reverses
the block rigidly to `[b, b + p - 1]` where `b = runStart + runEnd + 1 - (a + p)`. -/
theorem runRevPerm_block {N p : ℕ} (hp : 0 < p) (P : Fin N → Prop) [DecidablePred P]
    {a : ℕ} (haN : a + p ≤ N)
    (hP : ∀ s : Fin p, P ⟨a + s.1, by omega⟩) :
    ∃ b : ℕ, b + p ≤ N ∧
      ∀ s : Fin p, (runRevPerm P ⟨a + s.1, by omega⟩).1 = b + (s.rev).1 := by
  let x₀ : Fin N := ⟨a, by omega⟩
  have hx₀ : P x₀ := by
    have h0 := hP ⟨0, hp⟩
    exact (show (⟨a + 0, by omega⟩ : Fin N) = x₀ from Fin.ext (Nat.add_zero a)) ▸ h0
  have hs0 := runStart_spec P hx₀
  have he0 := runEnd_spec P hx₀
  have hs0_le : runStart P x₀ ≤ a := hs0.1
  have he0_ge : a ≤ runEnd P x₀ := he0.1
  have he0_lt : runEnd P x₀ < N := he0.2.1
  have hall : ∀ s : Fin p, a + s.1 ≤ runEnd P x₀ := by
    intro s
    by_contra hgt
    push Not at hgt
    have hN : runEnd P x₀ + 1 < N := by omega
    have hnotP := he0.2.2.2 hN
    let s' : Fin p := ⟨runEnd P x₀ + 1 - a, by omega⟩
    have hPs' := hP s'
    have hfin : (⟨a + s'.1, by omega⟩ : Fin N) = ⟨runEnd P x₀ + 1, hN⟩ :=
      Fin.ext (by dsimp [s']; omega)
    rw [hfin] at hPs'
    exact hnotP hPs'
  have hap : a + p - 1 ≤ runEnd P x₀ := by
    have := hall ⟨p - 1, by omega⟩
    dsimp at this
    omega
  refine ⟨runStart P x₀ + runEnd P x₀ + 1 - (a + p), by omega, ?_⟩
  intro s
  have hPs := hP s
  have hst : runStart P ⟨a + s.1, by omega⟩ = runStart P x₀ :=
    runStart_eq_of_mem_run P hx₀ (by dsimp; omega) (hall s)
  have hed : runEnd P ⟨a + s.1, by omega⟩ = runEnd P x₀ :=
    runEnd_eq_of_mem_run P hx₀ (by dsimp; omega) (hall s)
  rw [runRevPerm_val_of_pred P hPs, hst, hed, Fin.val_rev]
  dsimp
  have := s.2
  omega

end RunReversal

section EndheredTwists

/-- The *left endhered twist* `letw(μ)` of a perfect matching `μ`: reverses all maximal
contiguous runs of starting points of `μ` while keeping ending points fixed. -/
def leftTwist {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.PerfectMatching (Fin (2 * n)) :=
  TauCeti.PerfectMatching.congr (runRevPerm (isStart μ)) μ

/-- The *right endhered twist* `retw(μ)` of a perfect matching `μ`: reverses all maximal
contiguous runs of ending points of `μ` while keeping starting points fixed. -/
def rightTwist {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.PerfectMatching (Fin (2 * n)) :=
  TauCeti.PerfectMatching.congr (runRevPerm (isEnd μ)) μ

/-- Evaluation of `leftTwist μ` at `x`. -/
theorem leftTwist_val_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    (leftTwist μ).val x = runRevPerm (isStart μ) (μ.val (runRevPerm (isStart μ) x)) := by
  rw [leftTwist, TauCeti.PerfectMatching.congr_val_apply]
  have hsymm : (runRevPerm (isStart μ)).symm = runRevPerm (isStart μ) := runRevPerm_inv _
  rw [hsymm]

/-- Evaluation of `rightTwist μ` at `x`. -/
theorem rightTwist_val_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) :
    (rightTwist μ).val x = runRevPerm (isEnd μ) (μ.val (runRevPerm (isEnd μ) x)) := by
  rw [rightTwist, TauCeti.PerfectMatching.congr_val_apply]
  have hsymm : (runRevPerm (isEnd μ)).symm = runRevPerm (isEnd μ) := runRevPerm_inv _
  rw [hsymm]

/-- `leftTwist` preserves the set of starting points of `μ`. -/
theorem isStart_leftTwist_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isStart (leftTwist μ) x ↔ isStart μ x := by
  let ρ := runRevPerm (isStart μ)
  rw [isStart_iff, leftTwist_val_apply]
  have h1 : x = ρ (ρ x) := (runRevPerm_apply_apply _ x).symm
  by_cases hx : isStart μ x
  · simp only [hx, iff_true]
    have hρx : isStart μ (ρ x) := (pred_runRevPerm_iff (isStart μ) x).mpr hx
    have hμρx : ¬ isStart μ (μ.val (ρ x)) :=
      (isEnd_iff_not_isStart μ _).mp ((isEnd_apply_iff_isStart μ _).mpr hρx)
    have hlt : ρ x < μ.val (ρ x) := (isStart_iff μ _).mp hρx
    conv_lhs => rw [h1]
    exact runRevPerm_lt_of_not_both (isStart μ) hlt (fun h ↦ hμρx h.2)
  · simp only [hx, iff_false, not_lt]
    have hρx : ¬ isStart μ (ρ x) := mt (pred_runRevPerm_iff (isStart μ) x).mp hx
    have hμρx : isStart μ (μ.val (ρ x)) :=
      (isStart_apply_iff_isEnd μ _).mpr ((isEnd_iff_not_isStart μ _).mpr hρx)
    have hlt : μ.val (ρ x) < ρ x := (isEnd_iff μ _).mp ((isEnd_iff_not_isStart μ _).mpr hρx)
    have hlt' : ρ (μ.val (ρ x)) < ρ (ρ x) :=
      runRevPerm_lt_of_not_both (isStart μ) hlt (fun h ↦ hρx h.2)
    rw [runRevPerm_apply_apply] at hlt'
    exact le_of_lt hlt'

/-- `rightTwist` preserves the set of ending points of `μ`. -/
theorem isEnd_rightTwist_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isEnd (rightTwist μ) x ↔ isEnd μ x := by
  let ρ := runRevPerm (isEnd μ)
  rw [isEnd_iff, rightTwist_val_apply]
  have h1 : x = ρ (ρ x) := (runRevPerm_apply_apply _ x).symm
  by_cases hx : isEnd μ x
  · simp only [hx, iff_true]
    have hρx : isEnd μ (ρ x) := (pred_runRevPerm_iff (isEnd μ) x).mpr hx
    have hμρx : ¬ isEnd μ (μ.val (ρ x)) :=
      (isStart_iff_not_isEnd μ _).mp ((isStart_apply_iff_isEnd μ _).mpr hρx)
    have hlt : μ.val (ρ x) < ρ x := (isEnd_iff μ _).mp hρx
    conv_rhs => rw [h1]
    exact runRevPerm_lt_of_not_both (isEnd μ) hlt (fun h ↦ hμρx h.1)
  · simp only [hx, iff_false, not_lt]
    have hρx : ¬ isEnd μ (ρ x) := mt (pred_runRevPerm_iff (isEnd μ) x).mp hx
    have hμρx : isEnd μ (μ.val (ρ x)) :=
      (isEnd_apply_iff_isStart μ _).mpr ((isStart_iff_not_isEnd μ _).mpr hρx)
    have hlt : ρ x < μ.val (ρ x) := (isStart_iff μ _).mp ((isStart_iff_not_isEnd μ _).mpr hρx)
    have hlt' : ρ (ρ x) < ρ (μ.val (ρ x)) :=
      runRevPerm_lt_of_not_both (isEnd μ) hlt (fun h ↦ hρx h.1)
    rw [runRevPerm_apply_apply] at hlt'
    exact le_of_lt hlt'

private theorem runRevPerm_congr_pred {N : ℕ} (P Q : Fin N → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x ↔ Q x) : runRevPerm P = runRevPerm Q := by
  have hPQ : P = Q := funext fun x ↦ propext (h x)
  subst hPQ
  congr!

/-- The left endhered twist is an involution on `TauCeti.PerfectMatching (Fin (2 * n))`. -/
@[simp]
theorem leftTwist_leftTwist {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    leftTwist (leftTwist μ) = μ := by
  have hρ : runRevPerm (isStart (leftTwist μ)) = runRevPerm (isStart μ) :=
    runRevPerm_congr_pred (isStart (leftTwist μ)) (isStart μ) (isStart_leftTwist_iff μ)
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [leftTwist_val_apply, hρ, leftTwist_val_apply, runRevPerm_apply_apply,
    runRevPerm_apply_apply]

/-- The right endhered twist is an involution on `TauCeti.PerfectMatching (Fin (2 * n))`. -/
@[simp]
theorem rightTwist_rightTwist {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    rightTwist (rightTwist μ) = μ := by
  have hρ : runRevPerm (isEnd (rightTwist μ)) = runRevPerm (isEnd μ) :=
    runRevPerm_congr_pred (isEnd (rightTwist μ)) (isEnd μ) (isEnd_rightTwist_iff μ)
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [rightTwist_val_apply, hρ, rightTwist_val_apply, runRevPerm_apply_apply,
    runRevPerm_apply_apply]

/-- Left endhered twist bundled as an involution equivalence on size-`n` matchings. -/
def leftTwistEquiv (n : ℕ) :
    TauCeti.PerfectMatching (Fin (2 * n)) ≃ TauCeti.PerfectMatching (Fin (2 * n)) where
  toFun := leftTwist
  invFun := leftTwist
  left_inv := leftTwist_leftTwist
  right_inv := leftTwist_leftTwist

/-- Right endhered twist bundled as an involution equivalence on size-`n` matchings. -/
def rightTwistEquiv (n : ℕ) :
    TauCeti.PerfectMatching (Fin (2 * n)) ≃ TauCeti.PerfectMatching (Fin (2 * n)) where
  toFun := rightTwist
  invFun := rightTwist
  left_inv := rightTwist_rightTwist
  right_inv := rightTwist_rightTwist

@[simp]
theorem leftTwistEquiv_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    leftTwistEquiv n μ = leftTwist μ := by rfl

@[simp]
theorem rightTwistEquiv_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    rightTwistEquiv n μ = rightTwist μ := by rfl

end EndheredTwists

section PatternSymmetries

/-- The complement of a permutation `π : Equiv.Perm (Fin p)`: `r ↦ (π r).rev`, corresponding to
the left endhered twist of `ofPerm π`. -/
def permComplement {p : ℕ} (π : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) :=
  Fin.revPerm * π

/-- The reverse of a permutation `π : Equiv.Perm (Fin p)`: `r ↦ π (r.rev)`, corresponding to
the right endhered twist of `ofPerm π`. -/
def permReverse {p : ℕ} (π : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) :=
  π * Fin.revPerm

@[simp]
theorem permComplement_apply {p : ℕ} (π : Equiv.Perm (Fin p)) (r : Fin p) :
    permComplement π r = (π r).rev := by rfl

@[simp]
theorem permReverse_apply {p : ℕ} (π : Equiv.Perm (Fin p)) (r : Fin p) :
    permReverse π r = π r.rev := by rfl

@[simp]
theorem permComplement_inv_apply {p : ℕ} (π : Equiv.Perm (Fin p)) (s : Fin p) :
    (permComplement π)⁻¹ s = π⁻¹ s.rev := by
  simp [permComplement, Equiv.Perm.mul_def]

@[simp]
theorem permReverse_inv_apply {p : ℕ} (π : Equiv.Perm (Fin p)) (s : Fin p) :
    (permReverse π)⁻¹ s = (π⁻¹ s).rev := by
  simp [permReverse, Equiv.Perm.mul_def]

@[simp]
theorem permComplement_permComplement {p : ℕ} (π : Equiv.Perm (Fin p)) :
    permComplement (permComplement π) = π := by
  ext r; simp

@[simp]
theorem permReverse_permReverse {p : ℕ} (π : Equiv.Perm (Fin p)) :
    permReverse (permReverse π) = π := by
  ext r; simp

/-- Applying `leftTwist` to the permutational matching `ofPerm π` yields
`ofPerm (permComplement π)`. -/
theorem leftTwist_ofPerm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    leftTwist (ofPerm π) = ofPerm (permComplement π) := by
  refine TauCeti.PerfectMatching.ext_of_eqOn (s := {x : Fin (2 * p) | p ≤ x.1}) ?_ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
    have hs : isStart (leftTwist (ofPerm π)) x :=
      (isStart_leftTwist_iff (ofPerm π) x).mpr (by
        rw [isStart_iff, Fin.lt_def]
        have hx' : x = ⟨(⟨x.1, hx⟩ : Fin p).1, by omega⟩ := Fin.ext rfl
        rw [hx', ofPerm_val_left]
        dsimp
        omega)
    by_contra hlt
    push Not at hlt
    have he : isEnd (leftTwist (ofPerm π)) ((leftTwist (ofPerm π)).val x) :=
      (isEnd_apply_iff_isStart _ x).mpr hs
    have hstart' : isStart (ofPerm π) ((leftTwist (ofPerm π)).val x) := by
      rw [isStart_iff, Fin.lt_def]
      have h1 : (leftTwist (ofPerm π)).val x =
          ⟨(⟨((leftTwist (ofPerm π)).val x).1, hlt⟩ : Fin p).1, by omega⟩ := Fin.ext rfl
      rw [h1, ofPerm_val_left]
      dsimp
      omega
    exact (isStart_iff_not_isEnd _ _).mp ((isStart_leftTwist_iff _ _).mpr hstart') he
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    let r : Fin p := ⟨x.1 - p, by omega⟩
    have hxeq : x = ⟨p + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
    rw [hxeq, leftTwist_val_apply]
    have hnotStart : ¬ isStart (ofPerm π) ⟨p + r.1, by omega⟩ := by
      rw [isStart_iff, Fin.lt_def, ofPerm_val_right]
      dsimp
      have := (π r).2
      omega
    rw [runRevPerm_of_not (isStart (ofPerm π)) hnotStart]
    have hval_r : (ofPerm π).val ⟨p + r.1, by omega⟩ = ⟨(π r).1, by omega⟩ :=
      Fin.ext (ofPerm_val_right π r)
    rw [hval_r]
    have hS : ∀ s : Fin p, isStart (ofPerm π) ⟨s.1, by omega⟩ := fun s ↦ by
      rw [isStart_iff, Fin.lt_def, ofPerm_val_left]
      dsimp
      omega
    have hS_pi : isStart (ofPerm π) ⟨(π r).1, by omega⟩ := hS (π r)
    have hst : runStart (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ = 0 := by
      have hs := runStart_spec (isStart (ofPerm π)) hS_pi
      by_contra hne
      have hpos : 0 < runStart (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ := by omega
      have hle' : runStart (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ ≤ (π r).1 := hs.1
      have hnot := hs.2.2 hpos (by have := (π r).2; omega)
      have hP := hS ⟨runStart (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ - 1, by
        have := (π r).2; omega⟩
      exact hnot hP
    have hed : runEnd (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ = p - 1 := by
      have he := runEnd_spec (isStart (ofPerm π)) hS_pi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hN : runEnd (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ + 1 < 2 * p := by omega
        have hnot := he.2.2.2 hN
        have hP := hS ⟨runEnd (isStart (ofPerm π)) ⟨(π r).1, by omega⟩ + 1, by
          have := (π r).2; omega⟩
        exact hnot hP
      · have h0 : p < 2 * p := by have := r.2; omega
        have hP := he.2.2.1 p (by dsimp; have := (π r).2; omega)
          (by have := (π r).2; omega) h0
        have hnot : ¬ isStart (ofPerm π) ⟨p, h0⟩ := by
          rw [isStart_iff, Fin.lt_def]
          have hfin : (⟨p, h0⟩ : Fin (2 * p)) = ⟨p + (⟨0, by omega⟩ : Fin p).1, by omega⟩ :=
            Fin.ext (Nat.add_zero p).symm
          rw [hfin, ofPerm_val_right]
          dsimp
          have := (π ⟨0, by omega⟩).2
          omega
        exact hnot hP
    apply Fin.ext
    rw [runRevPerm_val_of_pred (isStart (ofPerm π)) hS_pi, hst, hed, ofPerm_val_right,
      permComplement_apply, Fin.val_rev]
    dsimp
    have := (π r).2
    omega

/-- Applying `rightTwist` to the permutational matching `ofPerm π` yields
`ofPerm (permReverse π)`. -/
theorem rightTwist_ofPerm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    rightTwist (ofPerm π) = ofPerm (permReverse π) := by
  refine TauCeti.PerfectMatching.ext_of_eqOn (s := {x : Fin (2 * p) | x.1 < p}) ?_ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
    have he : isEnd (rightTwist (ofPerm π)) x :=
      (isEnd_rightTwist_iff (ofPerm π) x).mpr (by
        rw [isEnd_iff, Fin.lt_def]
        have hx' : x = ⟨p + (⟨x.1 - p, by omega⟩ : Fin p).1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx', ofPerm_val_right]
        dsimp
        have := (π ⟨x.1 - p, by omega⟩).2
        omega)
    by_contra hge
    push Not at hge
    have hs : isStart (rightTwist (ofPerm π)) ((rightTwist (ofPerm π)).val x) :=
      (isStart_apply_iff_isEnd _ x).mpr he
    have hend' : isEnd (ofPerm π) ((rightTwist (ofPerm π)).val x) := by
      rw [isEnd_iff, Fin.lt_def]
      have h1 : (rightTwist (ofPerm π)).val x =
          ⟨p + (⟨((rightTwist (ofPerm π)).val x).1 - p, by omega⟩ : Fin p).1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      conv_lhs => rw [h1]
      rw [ofPerm_val_right]
      have := (π ⟨((rightTwist (ofPerm π)).val x).1 - p, by omega⟩).2
      omega
    exact (isStart_iff_not_isEnd _ _).mp hs ((isEnd_rightTwist_iff _ _).mpr hend')
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    let s : Fin p := ⟨x.1, hx⟩
    have hxeq : x = ⟨s.1, by omega⟩ := Fin.ext rfl
    rw [hxeq, rightTwist_val_apply]
    have hnotEnd : ¬ isEnd (ofPerm π) ⟨s.1, by omega⟩ := by
      rw [isEnd_iff, Fin.lt_def, ofPerm_val_left]
      dsimp
      omega
    rw [runRevPerm_of_not (isEnd (ofPerm π)) hnotEnd]
    have hval_s : (ofPerm π).val ⟨s.1, by omega⟩ = ⟨p + (π⁻¹ s).1, by omega⟩ :=
      Fin.ext (ofPerm_val_left π s)
    rw [hval_s]
    have hE : ∀ r : Fin p, isEnd (ofPerm π) ⟨p + r.1, by omega⟩ := fun r ↦ by
      rw [isEnd_iff, Fin.lt_def, ofPerm_val_right]
      dsimp
      have := (π r).2
      omega
    let y : Fin (2 * p) := ⟨p + (π⁻¹ s).1, by omega⟩
    have hE_pi : isEnd (ofPerm π) y := hE (π⁻¹ s)
    have hst : runStart (isEnd (ofPerm π)) y = p := by
      have hs := runStart_spec (isEnd (ofPerm π)) hE_pi
      have hy_val : y.1 = p + (π⁻¹ s).1 := rfl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hP := hs.2.1 (p - 1) (by omega) (by have := s.2; omega)
        have hnot : ¬ isEnd (ofPerm π) ⟨p - 1, by omega⟩ := by
          rw [isEnd_iff, Fin.lt_def]
          have hfin : (⟨p - 1, by omega⟩ : Fin (2 * p)) =
              ⟨(⟨p - 1, by have := s.2; omega⟩ : Fin p).1, by omega⟩ := Fin.ext rfl
          rw [hfin, ofPerm_val_left]
          dsimp
          omega
        exact hnot hP
      · have hpos : 0 < runStart (isEnd (ofPerm π)) y := by omega
        have hle' : runStart (isEnd (ofPerm π)) y ≤ y.1 := hs.1
        have hnot := hs.2.2 hpos (by omega)
        let r' : Fin p := ⟨runStart (isEnd (ofPerm π)) y - 1 - p, by
          have := (π⁻¹ s).2; omega⟩
        have hPr := hE r'
        have hfin : (⟨p + r'.1, by omega⟩ : Fin (2 * p)) =
            ⟨runStart (isEnd (ofPerm π)) y - 1, by omega⟩ :=
          Fin.ext (by dsimp [r']; omega)
        rw [hfin] at hPr
        exact hnot hPr
    have hed : runEnd (isEnd (ofPerm π)) y = 2 * p - 1 := by
      have he := runEnd_spec (isEnd (ofPerm π)) hE_pi
      have hy_val : y.1 = p + (π⁻¹ s).1 := rfl
      by_contra hne
      have hlt : runEnd (isEnd (ofPerm π)) y < 2 * p - 1 := by
        have := he.2.1; omega
      have hN : runEnd (isEnd (ofPerm π)) y + 1 < 2 * p := by omega
      have hnot := he.2.2.2 hN
      have hge' : y.1 ≤ runEnd (isEnd (ofPerm π)) y := he.1
      let r' : Fin p := ⟨runEnd (isEnd (ofPerm π)) y + 1 - p, by omega⟩
      have hPr := hE r'
      have hfin : (⟨p + r'.1, by omega⟩ : Fin (2 * p)) =
          ⟨runEnd (isEnd (ofPerm π)) y + 1, hN⟩ :=
        Fin.ext (by dsimp [r']; omega)
      rw [hfin] at hPr
      exact hnot hPr
    apply Fin.ext
    change (runRevPerm (isEnd (ofPerm π)) y).1 = _
    rw [runRevPerm_val_of_pred (isEnd (ofPerm π)) hE_pi, hst, hed, ofPerm_val_left,
      permReverse_inv_apply, Fin.val_rev]
    dsimp [y]
    have := (π⁻¹ s).2
    omega

/-- Action of `permReverse` on the size-3 patterns `pattern321`, `pattern231`, and
`pattern312`. -/
theorem permReverse_examples :
    permReverse pattern321 = pattern123 ∧
    permReverse pattern231 = pattern132 ∧
    permReverse pattern312 = pattern213 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> simp)

/-- Action of `permComplement` on the size-3 patterns `pattern321`, `pattern132`, and
`pattern213`. -/
theorem permComplement_examples :
    permComplement pattern321 = pattern123 ∧
    permComplement pattern132 = pattern312 ∧
    permComplement pattern213 = pattern231 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> simp)

end PatternSymmetries

section OccurrencePreservation

/-- Applying `leftTwist` maps occurrences of `π` bijectively to occurrences of
`permComplement π`. -/
theorem occurrenceCount_leftTwist {n p : ℕ} (hp : 0 < p)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (π : Equiv.Perm (Fin p)) :
    occurrenceCount (leftTwist μ) (permComplement π) = occurrenceCount μ π := by
  suffices hle : ∀ (ν : TauCeti.PerfectMatching (Fin (2 * n))) (σ : Equiv.Perm (Fin p)),
      occurrenceCount ν σ ≤ occurrenceCount (leftTwist ν) (permComplement σ) by
    refine le_antisymm ?_ (hle μ π)
    have h := hle (leftTwist μ) (permComplement π)
    rwa [leftTwist_leftTwist, permComplement_permComplement] at h
  intro ν σ
  rw [occurrenceCount_def, occurrenceCount_def]
  have hmap : ∀ ij ∈ occurrenceFinset ν σ,
      ∃ i' : Fin (2 * n), HasOccurrence (leftTwist ν) (permComplement σ) i'.1 ij.2.1 ∧
        i'.1 + (p - 1) = (runRevPerm (isStart ν) ij.1).1 := by
    intro ij hij
    have hocc : HasOccurrence ν σ ij.1.1 ij.2.1 := (mem_occurrenceFinset ν σ ij).mp hij
    have hij_le := hocc.left_add_le
    have hjn_le := hocc.right_add_le
    have hS : ∀ s : Fin p, isStart ν ⟨ij.1.1 + s.1, by omega⟩ := fun s ↦ hocc.isStart s
    obtain ⟨b, hbN, hb⟩ := runRevPerm_block hp (isStart ν) (a := ij.1.1) (by omega) hS
    have hb_lt : b < 2 * n := by omega
    refine ⟨⟨b, hb_lt⟩, ?_, ?_⟩
    · rw [hasOccurrence_iff_right]
      have hbp : b + p ≤ ij.2.1 := by
        have h0 := hb ⟨0, hp⟩
        have hnot : ¬ isStart ν ij.2 :=
          (isStart_iff_not_isEnd ν ij.2).not.mpr (not_not.mpr (by
            have := hocc.isEnd ⟨0, hp⟩
            exact (show (⟨ij.2.1 + 0, by omega⟩ : Fin (2 * n)) = ij.2 from
              Fin.ext (Nat.add_zero _)) ▸ this))
        have hlt_ij : ij.1 < ij.2 := Fin.lt_def.mpr (by omega)
        have hlt' := runRevPerm_lt_of_not_both (isStart ν) hlt_ij (fun h ↦ hnot h.2)
        rw [runRevPerm_of_not (isStart ν) hnot, Fin.lt_def] at hlt'
        have hfin : (⟨ij.1.1 + 0, by omega⟩ : Fin (2 * n)) = ij.1 := Fin.ext (Nat.add_zero _)
        rw [hfin] at h0
        dsimp at h0
        omega
      refine ⟨hbp, hjn_le, fun r ↦ ?_⟩
      rw [leftTwist_val_apply]
      have hnotEnd : ¬ isStart ν ⟨ij.2.1 + r.1, by omega⟩ :=
        (isStart_iff_not_isEnd ν _).not.mpr (not_not.mpr (hocc.isEnd r))
      rw [runRevPerm_of_not (isStart ν) hnotEnd]
      have hνr : ν.val ⟨ij.2.1 + r.1, by omega⟩ = ⟨ij.1.1 + (σ r).1, by omega⟩ :=
        Fin.ext (((hasOccurrence_iff_right ν σ ij.1.1 ij.2.1).mp hocc).2.2 r)
      rw [hνr, hb (σ r), permComplement_apply]
    · have h0 := hb ⟨0, hp⟩
      have hfin : (⟨ij.1.1 + 0, by omega⟩ : Fin (2 * n)) = ij.1 := Fin.ext (Nat.add_zero _)
      rw [hfin] at h0
      dsimp at h0 ⊢
      omega
  classical
  refine Finset.card_le_card_of_injOn
    (fun ij ↦ if h : ij ∈ occurrenceFinset ν σ then ((hmap ij h).choose, ij.2) else ij) ?_ ?_
  · intro ij hij
    have hij' : ij ∈ occurrenceFinset ν σ := hij
    simp only [Finset.mem_coe, hij', ↓reduceDIte, mem_occurrenceFinset]
    exact (hmap ij hij').choose_spec.1
  · intro ij₁ h₁ ij₂ h₂ heq
    have h₁' : ij₁ ∈ occurrenceFinset ν σ := h₁
    have h₂' : ij₂ ∈ occurrenceFinset ν σ := h₂
    simp only [h₁', h₂', ↓reduceDIte, Prod.mk.injEq] at heq
    have hs₁ := (hmap ij₁ h₁').choose_spec.2
    have hs₂ := (hmap ij₂ h₂').choose_spec.2
    have hval_eq : (runRevPerm (isStart ν) ij₁.1).1 = (runRevPerm (isStart ν) ij₂.1).1 := by
      have := congrArg Fin.val heq.1
      omega
    have hfst : ij₁.1 = ij₂.1 := (runRevPerm (isStart ν)).injective (Fin.ext hval_eq)
    exact Prod.ext hfst heq.2

/-- Applying `rightTwist` maps occurrences of `π` bijectively to occurrences of
`permReverse π`. -/
theorem occurrenceCount_rightTwist {n p : ℕ} (hp : 0 < p)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (π : Equiv.Perm (Fin p)) :
    occurrenceCount (rightTwist μ) (permReverse π) = occurrenceCount μ π := by
  suffices hle : ∀ (ν : TauCeti.PerfectMatching (Fin (2 * n))) (σ : Equiv.Perm (Fin p)),
      occurrenceCount ν σ ≤ occurrenceCount (rightTwist ν) (permReverse σ) by
    refine le_antisymm ?_ (hle μ π)
    have h := hle (rightTwist μ) (permReverse π)
    rwa [rightTwist_rightTwist, permReverse_permReverse] at h
  intro ν σ
  rw [occurrenceCount_def, occurrenceCount_def]
  have hmap : ∀ ij ∈ occurrenceFinset ν σ,
      ∃ j' : Fin (2 * n), HasOccurrence (rightTwist ν) (permReverse σ) ij.1.1 j'.1 ∧
        j'.1 + (p - 1) = (runRevPerm (isEnd ν) ij.2).1 := by
    intro ij hij
    have hocc : HasOccurrence ν σ ij.1.1 ij.2.1 := (mem_occurrenceFinset ν σ ij).mp hij
    have hij_le := hocc.left_add_le
    have hjn_le := hocc.right_add_le
    have hE : ∀ r : Fin p, isEnd ν ⟨ij.2.1 + r.1, by omega⟩ := fun r ↦ hocc.isEnd r
    obtain ⟨b, hbN, hb⟩ := runRevPerm_block hp (isEnd ν) (a := ij.2.1) (by omega) hE
    have hb_lt : b < 2 * n := by omega
    refine ⟨⟨b, hb_lt⟩, ?_, ?_⟩
    · rw [hasOccurrence_def]
      have hip : ij.1.1 + p ≤ b := by
        have hlast := hb ⟨p - 1, by omega⟩
        have hnot : ¬ isEnd ν ⟨ij.1.1 + (p - 1), by omega⟩ :=
          (isStart_iff_not_isEnd ν _).mp (hocc.isStart ⟨p - 1, by omega⟩)
        have hlt_ij : (⟨ij.1.1 + (p - 1), by omega⟩ : Fin (2 * n)) <
            ⟨ij.2.1 + (p - 1), by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
        have hlt' := runRevPerm_lt_of_not_both (isEnd ν) hlt_ij (fun h ↦ hnot h.1)
        rw [runRevPerm_of_not (isEnd ν) hnot, Fin.lt_def] at hlt'
        rw [hlast, Fin.val_rev] at hlt'
        dsimp at hlt'
        omega
      refine ⟨hip, hbN, fun s ↦ ?_⟩
      rw [rightTwist_val_apply]
      have hnotEnd : ¬ isEnd ν ⟨ij.1.1 + s.1, by omega⟩ :=
        (isStart_iff_not_isEnd ν _).mp (hocc.isStart s)
      rw [runRevPerm_of_not (isEnd ν) hnotEnd]
      have hνs : ν.val ⟨ij.1.1 + s.1, by omega⟩ = ⟨ij.2.1 + (σ⁻¹ s).1, by omega⟩ :=
        Fin.ext (((hasOccurrence_def ν σ ij.1.1 ij.2.1).mp hocc).2.2 s)
      rw [hνs, hb (σ⁻¹ s), permReverse_inv_apply]
    · have h0 := hb ⟨0, hp⟩
      have hfin : (⟨ij.2.1 + 0, by omega⟩ : Fin (2 * n)) = ij.2 := Fin.ext (Nat.add_zero _)
      rw [hfin] at h0
      dsimp at h0 ⊢
      omega
  classical
  refine Finset.card_le_card_of_injOn
    (fun ij ↦ if h : ij ∈ occurrenceFinset ν σ then (ij.1, (hmap ij h).choose) else ij) ?_ ?_
  · intro ij hij
    have hij' : ij ∈ occurrenceFinset ν σ := hij
    simp only [Finset.mem_coe, hij', ↓reduceDIte, mem_occurrenceFinset]
    exact (hmap ij hij').choose_spec.1
  · intro ij₁ h₁ ij₂ h₂ heq
    have h₁' : ij₁ ∈ occurrenceFinset ν σ := h₁
    have h₂' : ij₂ ∈ occurrenceFinset ν σ := h₂
    simp only [h₁', h₂', ↓reduceDIte, Prod.mk.injEq] at heq
    have hs₁ := (hmap ij₁ h₁').choose_spec.2
    have hs₂ := (hmap ij₂ h₂').choose_spec.2
    have hval_eq : (runRevPerm (isEnd ν) ij₁.2).1 = (runRevPerm (isEnd ν) ij₂.2).1 := by
      have := congrArg Fin.val heq.2
      omega
    have hsnd : ij₁.2 = ij₂.2 := (runRevPerm (isEnd ν)).injective (Fin.ext hval_eq)
    exact Prod.ext heq.1 hsnd

end OccurrencePreservation

section SymmetryTheorems

/-- If `0 < p` and `π = permComplement τ` (the left-twist partner of `τ`), then `π` and `τ` have
symmetric joint distribution `jointPatternDist π τ n k m = jointPatternDist τ π n k m`. -/
theorem jointPatternDist_eq_of_permComplement {p : ℕ} (hp : 0 < p) {π τ : Equiv.Perm (Fin p)}
    (h : π = permComplement τ) (n k m : ℕ) :
    jointPatternDist π τ n k m = jointPatternDist τ π n k m := by
  subst h
  rw [jointPatternDist_def, jointPatternDist_def]
  refine Finset.card_bij (fun μ _ ↦ leftTwist μ) ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    refine ⟨?_, ?_⟩
    · have h1 := occurrenceCount_leftTwist hp μ (permComplement τ)
      rw [permComplement_permComplement] at h1
      exact h1.trans hμ.1
    · exact (occurrenceCount_leftTwist hp μ τ).trans hμ.2
  · intro μ₁ _ μ₂ _ heq
    have := congrArg leftTwist heq
    rwa [leftTwist_leftTwist, leftTwist_leftTwist] at this
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨leftTwist ν, ?_, leftTwist_leftTwist ν⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · exact (occurrenceCount_leftTwist hp ν τ).trans hν.1
    · have h1 := occurrenceCount_leftTwist hp ν (permComplement τ)
      rw [permComplement_permComplement] at h1
      exact h1.trans hν.2

/-- If `0 < p` and `π = permReverse τ` (the right-twist partner of `τ`), then `π` and `τ` have
symmetric joint distribution `jointPatternDist π τ n k m = jointPatternDist τ π n k m`. -/
theorem jointPatternDist_eq_of_permReverse {p : ℕ} (hp : 0 < p) {π τ : Equiv.Perm (Fin p)}
    (h : π = permReverse τ) (n k m : ℕ) :
    jointPatternDist π τ n k m = jointPatternDist τ π n k m := by
  subst h
  rw [jointPatternDist_def, jointPatternDist_def]
  refine Finset.card_bij (fun μ _ ↦ rightTwist μ) ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    refine ⟨?_, ?_⟩
    · have h1 := occurrenceCount_rightTwist hp μ (permReverse τ)
      rw [permReverse_permReverse] at h1
      exact h1.trans hμ.1
    · exact (occurrenceCount_rightTwist hp μ τ).trans hμ.2
  · intro μ₁ _ μ₂ _ heq
    have := congrArg rightTwist heq
    rwa [rightTwist_rightTwist, rightTwist_rightTwist] at this
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨rightTwist ν, ?_, rightTwist_rightTwist ν⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · exact (occurrenceCount_rightTwist hp ν τ).trans hν.1
    · have h1 := occurrenceCount_rightTwist hp ν (permReverse τ)
      rw [permReverse_permReverse] at h1
      exact h1.trans hν.2

/-- If `0 < p` and `π = permComplement τ`, then `π` and `τ` are equidistributed:
`patternDist π n k = patternDist τ n k`. -/
theorem patternDist_eq_of_permComplement {p : ℕ} (hp : 0 < p) {π τ : Equiv.Perm (Fin p)}
    (h : π = permComplement τ) (n k : ℕ) :
    patternDist π n k = patternDist τ n k := by
  rw [← sum_jointPatternDist_right hp π τ n k, ← sum_jointPatternDist_right hp τ π n k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact jointPatternDist_eq_of_permComplement hp h n k m

/-- If `0 < p` and `π = permReverse τ`, then `π` and `τ` are equidistributed:
`patternDist π n k = patternDist τ n k`. -/
theorem patternDist_eq_of_permReverse {p : ℕ} (hp : 0 < p) {π τ : Equiv.Perm (Fin p)}
    (h : π = permReverse τ) (n k : ℕ) :
    patternDist π n k = patternDist τ n k := by
  rw [← sum_jointPatternDist_right hp π τ n k, ← sum_jointPatternDist_right hp τ π n k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact jointPatternDist_eq_of_permReverse hp h n k m

/-- For `0 < p`, the joint distribution of the identity pattern `patternId p` (`1 ... p`) and the
reversing pattern `patternRev p` (`p ... 1`) is symmetric in `(k, m)`. -/
theorem jointPatternDist_patternId_patternRev {p : ℕ} (hp : 0 < p) (n k m : ℕ) :
    jointPatternDist (patternId p) (patternRev p) n k m =
      jointPatternDist (patternRev p) (patternId p) n k m := by
  refine jointPatternDist_eq_of_permReverse hp ?_ n k m
  ext r
  simp

/-- The number of size-`n` matchings containing `k` occurrences of `pattern21` and `m`
occurrences of `pattern12` equals the number containing `m` occurrences of `pattern21` and `k`
occurrences of `pattern12`. -/
theorem jointPatternDist_pattern21_pattern12 (n k m : ℕ) :
    jointPatternDist pattern21 pattern12 n k m = jointPatternDist pattern21 pattern12 n m k := by
  have h12 : pattern12 = patternId 2 := by ext x; fin_cases x <;> simp
  have h21 : pattern21 = patternRev 2 := by ext x; fin_cases x <;> simp
  have hsym : jointPatternDist pattern12 pattern21 n m k =
      jointPatternDist pattern21 pattern12 n m k := by
    rw [h12, h21]
    exact jointPatternDist_patternId_patternRev (p := 2) (by omega) n m k
  have hswap : jointPatternDist pattern12 pattern21 n m k =
      jointPatternDist pattern21 pattern12 n k m := by
    rw [jointPatternDist_def, jointPatternDist_def]
    congr 1; ext μ; simp [and_comm]
  exact hswap.symm.trans hsym

/-- Patterns `21` and `12` are equidistributed in perfect matchings of every size `n`. -/
theorem patternDist_pattern21_eq_pattern12 (n k : ℕ) :
    patternDist pattern21 n k = patternDist pattern12 n k :=
  patternDist_eq_of_permReverse (p := 2) (by omega) (by ext x; fin_cases x <;> simp) n k

/-- Patterns `21` and `12` are Wilf equivalent. -/
theorem wilfEquiv_pattern21_pattern12 : WilfEquiv pattern21 pattern12 := by
  rw [wilfEquiv_def]
  exact fun n _ ↦ patternDist_pattern21_eq_pattern12 n 0

/-- First equidistribution class of size-3 patterns: `pattern321` and `pattern123` have the same
distribution across matchings of every size `n`. -/
theorem patternDist_size3_class1 (n k : ℕ) :
    patternDist pattern321 n k = patternDist pattern123 n k :=
  patternDist_eq_of_permReverse (p := 3) (by omega) (by ext x; fin_cases x <;> simp) n k

/-- Second equidistribution class of size-3 patterns: `pattern132`, `pattern213`, `pattern231`,
and `pattern312` all have the same distribution across matchings of every size `n`. -/
theorem patternDist_size3_class2 (n k : ℕ) :
    patternDist pattern132 n k = patternDist pattern213 n k ∧
    patternDist pattern132 n k = patternDist pattern231 n k ∧
    patternDist pattern132 n k = patternDist pattern312 n k := by
  have h132_231 : patternDist pattern132 n k = patternDist pattern231 n k :=
    patternDist_eq_of_permReverse (p := 3) (by omega) (by ext x; fin_cases x <;> simp) n k
  have h132_312 : patternDist pattern132 n k = patternDist pattern312 n k :=
    patternDist_eq_of_permComplement (p := 3) (by omega) (by ext x; fin_cases x <;> simp) n k
  have h213_231 : patternDist pattern213 n k = patternDist pattern231 n k :=
    patternDist_eq_of_permComplement (p := 3) (by omega) (by ext x; fin_cases x <;> simp) n k
  exact ⟨h132_231.trans h213_231.symm, h132_231, h132_312⟩

end SymmetryTheorems

end Papers.arxiv_2404_18802
