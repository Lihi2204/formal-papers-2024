module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10145.SimplexEquivalence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anisotropic Simplex Admissibility Equivalences

Rank-1 lattice admissibility equivalences and reduced collision characterizations for weighted
anisotropic simplices `\mathcal{S}_{w,u} = \{k \in \mathbb{N}_0^d \mid \|k\|_{w,\ell_1} \le u\}`
with positive coordinate weights `w_1, \dots, w_d > 0` and level `u > 0`, formalized under standard
Lean axioms.

We define the pairwise maximum support weight `\alpha_{h,h'} = \max_{j \in \mathrm{supp}(h) \cup
\mathrm{supp}(h')} w_j` and extend the greedy coordinate-shifting framework from isotropic simplices
to `\mathcal{S}_{w,u}`. We prove that Plan A admissibility on `\mathcal{S}_{w,u}` is equivalent to
Plan C admissibility (or its support-overlap-at-most-`1` refinement), the axis-floor non-congruence
`2 \lfloor u / w_j \rfloor z_j \not\equiv 0 \pmod{n}` whenever `w_j \le u` (redundant for odd `n`),
and non-collision on high-sum pairs `\|h\|_{w,\ell_1} + \|h'\|_{w,\ell_1} > 2u - \alpha_{h,h'}`.
We then establish the maximal-element characterization over `\mathcal{M}(\mathcal{E}_{\le}(
\mathcal{S}_{w,u}))` and the weighted-norm-difference characterization `|\|h'\|_{w,\ell_1} -
\|h\|_{w,\ell_1}| \le \alpha_{h,h'}` (together with its support-overlap-at-most-`1` / high-sum
refinement and a 2D sharpness example showing the high-sum disjunct cannot be dropped), and
verify joint non-vacuity on `\mathcal{S}_{(1,2), 3}` at optimal modulus `n = 13`.

## Main declarations

- `Papers.arxiv_2406_10145.pairMaxWeight`,
  `Papers.arxiv_2406_10145.pairMaxWeight_symm`,
  `Papers.arxiv_2406_10145.pairMaxWeight_nonneg`,
  `Papers.arxiv_2406_10145.le_pairMaxWeight_left`,
  `Papers.arxiv_2406_10145.le_pairMaxWeight_right`,
  `Papers.arxiv_2406_10145.sup'_le_pairMaxWeight`,
  `Papers.arxiv_2406_10145.pairMaxWeight_le_of_subset`: pairwise maximum support weight
  `\alpha_{h,h'}` and its symmetry, nonnegativity, and subset-monotonicity API.
- `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff_of_odd`: Plan A vs. Plan C
  equivalences on `\mathcal{S}_{w,u}` via axis-floor and high-sum conditions (general and odd `n`).
- `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff_maximal`: maximal-element
  characterization of Plan A admissibility on `\mathcal{S}_{w,u}`.
- `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff_norm_diff_le_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_simplexSet_iff_norm_diff_le`,
  `Papers.arxiv_2406_10145.anisotropic_norm_diff_support_le_one_high_sum_counterexample`:
  weighted-norm-difference Plan A characterizations and 2D sharpness of the high-sum disjunct.
- `Papers.arxiv_2406_10145.isAdmissible_planA_anisotropic_two_dim_example`: concrete 2D
  non-vacuity witness on `\mathcal{S}_{(1,2), 3}` achieving optimal modulus `n = 13` with
  `z = (1, 5)`.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`, Section 4.3, lines 1227–1332): pairwise
  support maximum weight
  `\alpha_{h,h'}`, anisotropic simplex Plan A vs. Plan C equivalence (general and odd `n`), and
  maximal-element and weighted-norm-difference Plan A characterizations.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Pairwise Maximum Support Weight -/

private theorem dotProduct_sub_modEq_zero_iff {d : ℕ} {h h' z : Fin d → ℤ} {m : ℤ} :
    dotProduct (h - h') z ≡ 0 [ZMOD m] ↔ dotProduct h z ≡ dotProduct h' z [ZMOD m] := by
  rw [sub_dotProduct]
  exact ⟨fun hm ↦ by simpa using hm.add_right (dotProduct h' z),
    fun hm ↦ by simpa using hm.sub_right (dotProduct h' z)⟩

private theorem exists_nat_first_step (P : ℕ → Prop) {M : ℕ} (hM : P M) :
    P 0 ∨ ∃ t < M, ¬ P t ∧ P (t + 1) := by
  classical
  induction M with
  | zero => exact Or.inl hM
  | succ m ih =>
    by_cases hm : P m
    · rcases ih hm with h0 | ⟨t, ht, hnt, hpt⟩
      · exact Or.inl h0
      · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hnt, hpt⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, hm, hM⟩

private theorem two_mul_modEq_zero_iff_of_odd {n : ℕ} (hn : Odd n) {x : ℤ} :
    2 * x ≡ 0 [ZMOD (n : ℤ)] ↔ x ≡ 0 [ZMOD (n : ℤ)] := by
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ by simpa using hmod.mul_left 2⟩
  rw [Int.modEq_zero_iff_dvd] at hmod ⊢
  rcases hmod with ⟨q, hq⟩; rcases hn with ⟨m, rfl⟩
  have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [hcast] at hq ⊢
  refine ⟨((m : ℤ) + 1) * q - x, ?_⟩
  calc x = ((m : ℤ) + 1) * (2 * x) - x * (2 * (m : ℤ) + 1) := by ring
    _ = (2 * (m : ℤ) + 1) * (((m : ℤ) + 1) * q - x) := by rw [hq]; ring

/-- Pairwise maximum support weight `\alpha_{h,h'} = \max_{j \in \mathrm{supp}(h) \cup
\mathrm{supp}(h')} w_j`, returning `0` when both `h` and `h'` are zero. -/
noncomputable def pairMaxWeight {d : ℕ} (w : Fin d → ℝ) (h h' : Fin d → ℤ) : ℝ :=
  if hne : (intCoordSupport h ∪ intCoordSupport h').Nonempty then
    (intCoordSupport h ∪ intCoordSupport h').sup' hne w
  else 0

theorem pairMaxWeight_def {d : ℕ} (w : Fin d → ℝ) (h h' : Fin d → ℤ) :
    pairMaxWeight w h h' =
      if hne : (intCoordSupport h ∪ intCoordSupport h').Nonempty then
        (intCoordSupport h ∪ intCoordSupport h').sup' hne w
      else 0 := rfl

@[simp]
theorem pairMaxWeight_zero_zero {d : ℕ} (w : Fin d → ℝ) :
    pairMaxWeight w 0 0 = 0 := by
  simp [pairMaxWeight]

/-- Symmetry of the pairwise maximum support weight `\alpha_{h,h'} = \alpha_{h',h}`. -/
theorem pairMaxWeight_symm {d : ℕ} (w : Fin d → ℝ) (h h' : Fin d → ℤ) :
    pairMaxWeight w h h' = pairMaxWeight w h' h := by
  simp only [pairMaxWeight, Finset.union_comm]

@[simp]
theorem pairMaxWeight_neg_left {d : ℕ} (w : Fin d → ℝ) (h h' : Fin d → ℤ) :
    pairMaxWeight w (-h) h' = pairMaxWeight w h h' := by
  simp only [pairMaxWeight, intCoordSupport_neg]

@[simp]
theorem pairMaxWeight_neg_right {d : ℕ} (w : Fin d → ℝ) (h h' : Fin d → ℤ) :
    pairMaxWeight w h (-h') = pairMaxWeight w h h' := by
  simp only [pairMaxWeight, intCoordSupport_neg]

/-- `pairMaxWeight w h h'` is nonnegative whenever all weights `w_j` are nonnegative. -/
theorem pairMaxWeight_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j) (h h' : Fin d → ℤ) :
    0 ≤ pairMaxWeight w h h' := by
  rw [pairMaxWeight_def]; split_ifs with hne
  · rcases hne with ⟨j, hj⟩; exact (hw j).trans (Finset.le_sup' w hj)
  · exact le_rfl

/-- Every coordinate `j` in `\mathrm{supp}(h)` has weight at most `pairMaxWeight w h h'`. -/
theorem le_pairMaxWeight_left {d : ℕ} (w : Fin d → ℝ) {h h' : Fin d → ℤ} {j : Fin d}
    (hj : j ∈ intCoordSupport h) : w j ≤ pairMaxWeight w h h' := by
  have hmem : j ∈ intCoordSupport h ∪ intCoordSupport h' := Finset.mem_union_left _ hj
  rw [pairMaxWeight_def]; split_ifs with hne
  · exact Finset.le_sup' w hmem
  · exact absurd ⟨j, hmem⟩ hne

/-- Every coordinate `j` in `\mathrm{supp}(h')` has weight at most `pairMaxWeight w h h'`. -/
theorem le_pairMaxWeight_right {d : ℕ} (w : Fin d → ℝ) {h h' : Fin d → ℤ} {j : Fin d}
    (hj : j ∈ intCoordSupport h') : w j ≤ pairMaxWeight w h h' := by
  rw [pairMaxWeight_symm]; exact le_pairMaxWeight_left w hj

/-- The supremum of `w` over any nonempty subset of `\mathrm{supp}(h) \cup \mathrm{supp}(h')` is
bounded above by `pairMaxWeight w h h'`. -/
theorem sup'_le_pairMaxWeight {d : ℕ} (w : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.Nonempty)
    {h h' : Fin d → ℤ} (hsub : S ⊆ intCoordSupport h ∪ intCoordSupport h') :
    S.sup' hS w ≤ pairMaxWeight w h h' := by
  rw [pairMaxWeight_def]; split_ifs with hne
  · exact Finset.sup'_le hS _ fun j hj ↦ Finset.le_sup' w (hsub hj)
  · exact absurd (hS.mono hsub) hne

/-- Monotonicity of `pairMaxWeight` under inclusion of joint supports for nonnegative weights. -/
theorem pairMaxWeight_le_of_subset {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    {a b h h' : Fin d → ℤ}
    (hsub : intCoordSupport a ∪ intCoordSupport b ⊆ intCoordSupport h ∪ intCoordSupport h') :
    pairMaxWeight w a b ≤ pairMaxWeight w h h' := by
  rw [pairMaxWeight_def]; split_ifs with hne
  · exact sup'_le_pairMaxWeight w hne hsub
  · exact pairMaxWeight_nonneg hw h h'

/-! ### 2. Plan A and Plan C Equivalences on Anisotropic Simplices -/

/-- Support-overlap-at-most-`1` refinement of Plan A admissibility on an anisotropic simplex
`\mathcal{S}_{w,u}` (`w > 0, u > 0, 0 < n`): Plan A holds iff Plan C non-collision holds on
pairs `h \neq h'` in `\mathcal{S}_{w,u}` with `\#(\mathrm{supp}(h) \cap \mathrm{supp}(h')) \le 1`,
`2 \lfloor u / w_j \rfloor z_j \not\equiv 0 \pmod{n}` for all `j` with `w_j \le u`, and no
high-sum pair `\|h\|_{w,\ell_1} + \|h'\|_{w,\ell_1} > 2u - \alpha_{h,h'}` collides. -/
theorem isAdmissible_planA_simplexSet_iff_support_le_one {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      (∀ h ∈ simplexSet w u, ∀ h' ∈ simplexSet w u, h ≠ h' →
        (coordSupport h ∩ coordSupport h').card ≤ 1 → ∀ σ ∈ signFlips h,
          ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)])) ∧
      (∀ j : Fin d, w j ≤ u → ¬ (2 * (⌊u / w j⌋₊ : ℤ) * z j ≡ 0 [ZMOD (n : ℤ)])) ∧
      (∀ h ∈ mirroredSet (simplexSet w u), ∀ h' ∈ mirroredSet (simplexSet w u), h' ≠ h →
        2 * u - pairMaxWeight w h h' < weightedL1NormInt w h + weightedL1NormInt w h' →
        ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)])) := by
  refine ⟨fun hA ↦ ⟨fun h hh h' hh' hne _ σ hσ ↦
    hA.planC_of_planA.2 h hh h' hh' σ hσ hne, fun j hwj ↦ ?_,
    fun h hh h' hh' hne _ ↦ hA.2 h' hh' h hh hne⟩, fun ⟨hC1, h2fl, hhigh⟩ ↦ ?_⟩
  · let m := ⌊u / w j⌋₊
    have h1_div : (1 : ℝ) ≤ u / w j := (one_le_div (hw j)).mpr hwj
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1_div).ne'
    have hm_mem : (Pi.single j m : Fin d → ℕ) ∈ simplexSet w u := by
      rw [mem_simplexSet, weightedL1NormNat_single]
      calc w j * (m : ℝ) ≤ w j * (u / w j) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hu.le (hw j).le)) (hw j).le
        _ = u := mul_div_cancel₀ u (hw j).ne'
    have hm_ne : (Pi.single j m : Fin d → ℕ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 j; simp at this; omega
    simpa [dotProduct_natToIntMulti_single, mul_assoc] using
      two_mul_dotProduct_not_modEq_zero_of_planB hA.planB_of_planA hm_mem hm_ne
  · refine ⟨hn, fun h hh h' hh' hne hmod ↦ ?_⟩
    have hh_norm : weightedL1NormInt w h ≤ u := by
      rwa [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti] at hh
    have hh'_norm : weightedL1NormInt w h' ≤ u := by
      rwa [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti] at hh'
    obtain ⟨x, x', hdisj, hxx', hx_le, hx_sum, hx_supp, hx_mod⟩ :=
      exists_disjoint_reduction_weighted (fun j ↦ (hw j).le) hne hmod.symm
    have hx_mem : x ∈ simplexSet w u := by rw [mem_simplexSet]; linarith
    by_cases hx'_le : weightedL1NormNat w x' ≤ u
    · have hcard0 : (coordSupport x ∩ coordSupport x').card ≤ 1 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
      exact hC1 x hx_mem x' (mem_simplexSet.mpr hx'_le) hxx' hcard0 1 (one_mem_signFlips x)
        (by simpa [applySign_one] using hx_mod.symm)
    · push Not at hx'_le
      have hx'_ne : x' ≠ 0 := fun h0 ↦ by simp [h0] at hx'_le; linarith
      have hx'_supp : (coordSupport x').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt coordSupport_eq_empty_iff.mp hx'_ne)
      let α := (coordSupport x').sup' hx'_supp w
      have hα_le : α ≤ pairMaxWeight w h h' :=
        sup'_le_pairMaxWeight w hx'_supp (Finset.subset_union_right.trans hx_supp)
      by_cases hsum_gt : 2 * u - α < weightedL1NormNat w x + weightedL1NormNat w x'
      · exact hhigh h hh h' hh' hne.symm (by linarith) hmod.symm
      · push Not at hsum_gt
        let M := ∑ j, x' j
        let P : ℕ → Prop := fun t ↦ weightedL1NormNat w (x' - greedyShift x' t) ≤ u
        have hsubM : x' - greedyShift x' M = 0 := by
          rw [greedyShift_total]; exact funext fun _ ↦ Nat.sub_self _
        have hPM : P M := by
          simp only [P, hsubM, weightedL1NormNat_zero]; exact hu.le
        have hsub0 : x' - 0 = x' := funext fun _ ↦ Nat.sub_zero _
        have hP0 : ¬ P 0 := by
          simp only [P, greedyShift_zero, hsub0, not_le]; exact hx'_le
        rcases exists_nat_first_step P hPM with h0 | ⟨t, ht, hnt, hpt⟩
        · exact absurd h0 hP0
        · obtain ⟨j₁, hj₁, hstep⟩ := greedyShift_weighted_step w x' ht
          have hwj₁ : w j₁ ≤ α := Finset.le_sup' w hj₁
          have hyt_gt : u < weightedL1NormNat w (x' - greedyShift x' t) := not_le.mp hnt
          have hsub_t := weightedL1NormNat_sub_of_le w (greedyShift_le x' t)
          have hsub_t1 := weightedL1NormNat_sub_of_le w (greedyShift_le x' (t + 1))
          obtain ⟨habs, hdiff, _, _, hcard, hcol⟩ := greedyShift_props hdisj hxx' (t + 1)
          set s := greedyShift x' (t + 1)
          set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
          set y' : Fin d → ℕ := x' - s
          have hy'_gt : u - α < weightedL1NormNat w y' := by linarith
          have hy'_le : weightedL1NormNat w y' ≤ u := hpt
          have hy_le : weightedL1NormInt w y ≤ u := by
            rw [← weightedL1NormNat_intAbsMulti, habs, weightedL1NormNat_add]
            linarith
          have hy_mod : dotProduct (applySign (intSign y) (intAbsMulti y)) z ≡
              dotProduct (natToIntMulti y') z [ZMOD (n : ℤ)] := by
            rw [applySign_intSign_intAbsMulti]
            exact (dotProduct_sub_modEq_zero_iff.mp
              (by rw [hdiff]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod)).symm
          by_cases hy_eq : intAbsMulti y = y'
          · obtain ⟨hx0, j₀, hs1, hs_sing, hx'_sing⟩ := hcol hy_eq
            have hsupp_eq : coordSupport x' = {j₀} := by
              ext j; rw [hx'_sing]; simp only [mem_coordSupport, Finset.mem_singleton]
              by_cases hjj : j = j₀
              · subst hjj; simp; omega
              · simp [hjj]
            have hα_eq : α = w j₀ := by
              have hle1 : α ≤ w j₀ := Finset.sup'_le hx'_supp _ fun j hj ↦ by
                rw [hsupp_eq, Finset.mem_singleton] at hj; rw [hj]
              have hle2 : w j₀ ≤ α := Finset.le_sup' w (by rw [hsupp_eq]; simp)
              exact le_antisymm hle1 hle2
            have hy'_eq_s : y' = Pi.single j₀ (s j₀) := by
              rw [← hy_eq, habs, hx0, zero_add]; exact hs_sing
            have hy'_norm : weightedL1NormNat w y' = w j₀ * (s j₀ : ℝ) := by
              rw [hy'_eq_s, weightedL1NormNat_single]
            have hdiv_le : (s j₀ : ℝ) ≤ u / w j₀ :=
              (le_div_iff₀ (hw j₀)).mpr (by linarith)
            have hdiv_lt : u / w j₀ < (s j₀ : ℝ) + 1 :=
              (div_lt_iff₀ (hw j₀)).mpr (by rw [hα_eq] at hy'_gt; linarith)
            have hfl : ⌊u / w j₀⌋₊ = s j₀ :=
              (Nat.floor_eq_iff (div_nonneg hu.le (hw j₀).le)).mpr ⟨hdiv_le, hdiv_lt⟩
            have hwj₀_le : w j₀ ≤ u := by
              have h1r : (1 : ℝ) ≤ (s j₀ : ℝ) := by exact_mod_cast hs1
              nlinarith [hw j₀]
            have h2mod : 2 * (⌊u / w j₀⌋₊ : ℤ) * z j₀ ≡ 0 [ZMOD (n : ℤ)] := by
              rw [hfl]
              rw [hx0, hx'_sing, natToIntMulti_zero, zero_dotProduct,
                dotProduct_natToIntMulti_single] at hx_mod
              simpa [Nat.cast_mul, mul_assoc] using hx_mod
            exact h2fl j₀ hwj₀_le h2mod
          · exact hC1 (intAbsMulti y)
              (by rw [mem_simplexSet, weightedL1NormNat_intAbsMulti]; exact hy_le)
              y' (mem_simplexSet.mpr hy'_le) hy_eq hcard (intSign y) (intSign_mem_signFlips y)
              hy_mod

/-- Plan A admissibility on an anisotropic simplex `\mathcal{S}_{w,u}` (`w > 0, u > 0`) is
equivalent to Plan C admissibility, `2 \lfloor u / w_j \rfloor z_j \not\equiv 0 \pmod{n}` for all
`j` with `w_j \le u`, and non-collision on high-sum pairs
`\|h\|_{w,\ell_1} + \|h'\|_{w,\ell_1} > 2u - \alpha_{h,h'}`. -/
theorem isAdmissible_planA_simplexSet_iff {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    {u : ℝ} (hu : 0 < u) {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      IsAdmissible .planC (simplexSet w u) n z ∧
        (∀ j : Fin d, w j ≤ u → ¬ (2 * (⌊u / w j⌋₊ : ℤ) * z j ≡ 0 [ZMOD (n : ℤ)])) ∧
        (∀ h ∈ mirroredSet (simplexSet w u), ∀ h' ∈ mirroredSet (simplexSet w u), h' ≠ h →
          2 * u - pairMaxWeight w h h' < weightedL1NormInt w h + weightedL1NormInt w h' →
          ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)])) := by
  refine ⟨fun hA ↦ ?_, fun ⟨hC, h2fl, hhigh⟩ ↦ ?_⟩
  · obtain ⟨_, h2fl, hhigh⟩ := (isAdmissible_planA_simplexSet_iff_support_le_one hw hu hA.pos).mp hA
    exact ⟨hA.planC_of_planA, h2fl, hhigh⟩
  · exact (isAdmissible_planA_simplexSet_iff_support_le_one hw hu hC.pos).mpr
      ⟨fun h hh h' hh' hne _ σ hσ ↦ hC.2 h hh h' hh' σ hσ hne, h2fl, hhigh⟩

/-- Odd-modulus specialization of `isAdmissible_planA_simplexSet_iff`: when `n` is odd, the
`2 \lfloor u / w_j \rfloor z_j \not\equiv 0 \pmod{n}` requirement is redundant. -/
theorem isAdmissible_planA_simplexSet_iff_of_odd {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : Odd n) {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      IsAdmissible .planC (simplexSet w u) n z ∧
        (∀ h ∈ mirroredSet (simplexSet w u), ∀ h' ∈ mirroredSet (simplexSet w u), h' ≠ h →
          2 * u - pairMaxWeight w h h' < weightedL1NormInt w h + weightedL1NormInt w h' →
          ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)])) := by
  rw [isAdmissible_planA_simplexSet_iff hw hu]
  refine ⟨fun ⟨hC, _, hhigh⟩ ↦ ⟨hC, hhigh⟩, fun ⟨hC, hhigh⟩ ↦ ⟨hC, fun j hwj h2mod ↦ ?_, hhigh⟩⟩
  let m := ⌊u / w j⌋₊
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr
    (Nat.floor_pos.mpr ((one_le_div (hw j)).mpr hwj)).ne'
  have hm_mem : (Pi.single j m : Fin d → ℕ) ∈ simplexSet w u := by
    rw [mem_simplexSet, weightedL1NormNat_single]
    calc w j * (m : ℝ) ≤ w j * (u / w j) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hu.le (hw j).le)) (hw j).le
      _ = u := mul_div_cancel₀ u (hw j).ne'
  have h0_mem : (0 : Fin d → ℕ) ∈ simplexSet w u := by
    rw [mem_simplexSet, weightedL1NormNat_zero]; exact hu.le
  have hm_ne : (Pi.single j m : Fin d → ℕ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 j; simp at this; omega
  have h1mod : (m : ℤ) * z j ≡ 0 [ZMOD (n : ℤ)] :=
    (two_mul_modEq_zero_iff_of_odd hn).mp (by simpa [mul_assoc] using h2mod)
  refine hC.2 (Pi.single j m) hm_mem 0 h0_mem 1 (one_mem_signFlips _) hm_ne ?_
  simpa [applySign_one, dotProduct_natToIntMulti_single] using h1mod

/-! ### 3. Maximal-Element and Weighted-Norm-Difference Characterizations -/

/-- Maximal-element characterization of Plan A admissibility on an anisotropic simplex
`\mathcal{S}_{w,u}` (`w > 0, 0 < n`): it suffices to verify non-collision between every
`h \in \mathcal{M}(\mathcal{S}_{w,u})` and every `h' \in
\mathcal{M}(\mathcal{E}_{\le}(\mathcal{S}_{w,u}))` with `h \neq h'`. -/
theorem isAdmissible_planA_simplexSet_iff_maximal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    {u : ℝ} {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      ∀ h ∈ mirroredSet (simplexSet w u),
        ∀ h' ∈ mirroredSet (maximalSet (simplexSet w u)),
          h ≠ h' → ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' hne ↦
    hA.2 h' (mirroredSet_mono (maximalSet_subset _) hh') h hh hne.symm, fun hcond ↦ ?_⟩
  refine ⟨hn, fun h hh h' hh' hne hmod ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hne (Subsingleton.elim h h')
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    have hred : ∀ a b : Fin d → ℤ, a ∈ mirroredSet (simplexSet w u) →
        b ∈ mirroredSet (simplexSet w u) → a ≠ b →
        weightedL1NormInt w a ≤ weightedL1NormInt w b →
        0 ≤ b i → dotProduct b z ≡ dotProduct a z [ZMOD (n : ℤ)] → False := by
      intro a b ha hb hab hle hbi hab_mod
      rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti] at ha hb
      let δ : ℕ := ⌊(u - weightedL1NormInt w b) / w i⌋₊
      let y : Fin d → ℤ := a + Pi.single i (δ : ℤ)
      let y' : Fin d → ℤ := b + Pi.single i (δ : ℤ)
      have hsub : y' - y = b - a := funext fun j ↦ by simp [y, y']
      have hy_ne : y ≠ y' := fun heq ↦ hab <| by
        have h0 : b - a = 0 := by rw [← hsub, heq, sub_self]
        exact (sub_eq_zero.mp h0).symm
      have hy_mod : dotProduct y' z ≡ dotProduct y z [ZMOD (n : ℤ)] :=
        dotProduct_sub_modEq_zero_iff.mp
          (by rw [hsub]; exact dotProduct_sub_modEq_zero_iff.mpr hab_mod)
      have hy'_norm : weightedL1NormInt w y' = weightedL1NormInt w b + w i * (δ : ℝ) := by
        simp only [weightedL1NormInt_def]
        have hdiff_sum : (∑ j : Fin d, w j * |(y' j : ℝ)|) - (∑ j : Fin d, w j * |(b j : ℝ)|) =
            w i * (δ : ℝ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · have hbiR : (0 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hbi
            have hδR : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
            simp only [y', Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_natCast,
              abs_of_nonneg (add_nonneg hbiR hδR), abs_of_nonneg hbiR]; ring
          · intro j _ hji; simp [y', Pi.single_eq_of_ne hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        linarith
      have hy_norm_le : weightedL1NormInt w y ≤ weightedL1NormInt w a + w i * (δ : ℝ) := by
        simp only [weightedL1NormInt_def]
        have hdiff_sum : (∑ j : Fin d, w j * |(y j : ℝ)|) - (∑ j : Fin d, w j * |(a j : ℝ)|) ≤
            w i * (δ : ℝ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · have habs : |((a i : ℝ) + (δ : ℝ))| ≤ |(a i : ℝ)| + (δ : ℝ) :=
              (abs_add_le _ _).trans
                (le_of_eq (congrArg (|(a i : ℝ)| + ·) (abs_of_nonneg (Nat.cast_nonneg δ))))
            simp only [y, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_natCast]
            nlinarith [hw i]
          · intro j _ hji; simp [y, Pi.single_eq_of_ne hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        linarith
      have hdiv_nn : 0 ≤ (u - weightedL1NormInt w b) / w i :=
        div_nonneg (sub_nonneg.mpr hb) (hw i).le
      have hy'_le : weightedL1NormInt w y' ≤ u := by
        have hfl : (δ : ℝ) ≤ (u - weightedL1NormInt w b) / w i := Nat.floor_le hdiv_nn
        have hmul : w i * (δ : ℝ) ≤ u - weightedL1NormInt w b :=
          (le_div_iff₀' (hw i)).mp hfl
        linarith
      have hy'_gt : u - Finset.univ.inf' Finset.univ_nonempty w < weightedL1NormInt w y' := by
        have hlt : (u - weightedL1NormInt w b) / w i < (δ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul : u - weightedL1NormInt w b < w i * ((δ : ℝ) + 1) :=
          (div_lt_iff₀' (hw i)).mp hlt
        rw [hi]; linarith
      have hy_mem : y ∈ mirroredSet (simplexSet w u) := by
        rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti]; linarith
      have hy'_mem : y' ∈ mirroredSet (maximalSet (simplexSet w u)) := by
        rw [mem_mirroredSet, mem_maximalSet_simplexSet hw, weightedL1NormNat_intAbsMulti]
        exact ⟨hy'_gt, hy'_le⟩
      exact hcond y hy_mem y' hy'_mem hy_ne hy_mod
    rcases le_total (weightedL1NormInt w h) (weightedL1NormInt w h') with hle | hle
    · rcases le_total 0 (h' i) with hpos | hneg
      · exact hred h h' hh hh' hne hle hpos hmod.symm
      · exact hred (-h) (-h') (neg_mem_mirroredSet hh) (neg_mem_mirroredSet hh')
          (fun heq ↦ hne (neg_injective heq)) (by simpa using hle)
          (by simp only [Pi.neg_apply]; omega)
          (by simpa [neg_dotProduct] using hmod.symm.neg)
    · rcases le_total 0 (h i) with hpos | hneg
      · exact hred h' h hh' hh hne.symm hle hpos hmod
      · exact hred (-h') (-h) (neg_mem_mirroredSet hh') (neg_mem_mirroredSet hh)
          (fun heq ↦ hne.symm (neg_injective heq)) (by simpa using hle)
          (by simp only [Pi.neg_apply]; omega)
          (by simpa [neg_dotProduct] using hmod.neg)

/-- Weighted-norm-difference characterization of Plan A admissibility on `\mathcal{S}_{w,u}`
(`w > 0, 0 < n`) with support-overlap refinement: it suffices to test distinct pairs
`h, h' \in \mathcal{M}(\mathcal{S}_{w,u})` satisfying
`|\|h'\|_{w,\ell_1} - \|h\|_{w,\ell_1}| \le \alpha_{h,h'}` that either have support overlap at most
`1` or lie in the high-sum regime `\|h\|_{w,\ell_1} + \|h'\|_{w,\ell_1} > 2u - \alpha_{h,h'}`. -/
theorem isAdmissible_planA_simplexSet_iff_norm_diff_le_support_le_one {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) {u : ℝ} {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      ∀ h ∈ mirroredSet (simplexSet w u), ∀ h' ∈ mirroredSet (simplexSet w u), h' ≠ h →
        |weightedL1NormInt w h' - weightedL1NormInt w h| ≤ pairMaxWeight w h h' →
        ((intCoordSupport h ∩ intCoordSupport h').card ≤ 1 ∨
          2 * u - pairMaxWeight w h h' < weightedL1NormInt w h + weightedL1NormInt w h') →
        ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' hne _ _ ↦ hA.2 h' hh' h hh hne, fun hcond ↦ ?_⟩
  refine ⟨hn, fun h hh h' hh' hne hmod ↦ ?_⟩
  have hh_norm : weightedL1NormInt w h ≤ u := by
    rwa [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti] at hh
  have hh'_norm : weightedL1NormInt w h' ≤ u := by
    rwa [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti] at hh'
  obtain ⟨x, x', hdisj, hxx', hx_le, hx_sum, hx_supp, hx_mod⟩ :=
    exists_disjoint_reduction_weighted (fun j ↦ (hw j).le) hne hmod.symm
  have hx'_ne : x' ≠ 0 := fun h0 ↦ hxx' <| funext fun j ↦ by
    have hle0 : weightedL1NormNat w x ≤ 0 := by simpa [h0] using hx_le
    have hxj : w j * (x j : ℝ) ≤ 0 := by
      have hterm := Finset.single_le_sum (f := fun i ↦ w i * (x i : ℝ))
        (fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
      rw [← weightedL1NormNat_def] at hterm; linarith
    have hxr : (x j : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hxj (hw j)
    have hxn : x j = 0 := by exact_mod_cast le_antisymm hxr (Nat.cast_nonneg _)
    simp [h0, hxn]
  have hx'_supp : (coordSupport x').Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt coordSupport_eq_empty_iff.mp hx'_ne)
  let α := (coordSupport x').sup' hx'_supp w
  have hα_pos : 0 < α := by
    rcases hx'_supp with ⟨j, hj⟩; exact (hw j).trans_le (Finset.le_sup' w hj)
  have hα_le : α ≤ pairMaxWeight w h h' :=
    sup'_le_pairMaxWeight w hx'_supp (Finset.subset_union_right.trans hx_supp)
  by_cases hsum_gt : 2 * u - α < weightedL1NormNat w x + weightedL1NormNat w x'
  · have habs_le : |weightedL1NormInt w h' - weightedL1NormInt w h| ≤ pairMaxWeight w h h' := by
      rw [abs_le]; constructor <;> linarith
    exact hcond h hh h' hh' hne.symm habs_le (Or.inr (by linarith)) hmod.symm
  · push Not at hsum_gt
    let M := ∑ j, x' j
    let diff : ℕ → ℝ := fun t ↦
      weightedL1NormNat w (x' - greedyShift x' t) - weightedL1NormNat w (x + greedyShift x' t)
    let P : ℕ → Prop := fun t ↦ diff t ≤ α
    have hsub0 : x' - x' = 0 := funext fun _ ↦ Nat.sub_self _
    have hPM : P M := by
      simp only [P, diff, M, greedyShift_total, hsub0, weightedL1NormNat_zero,
        weightedL1NormNat_add]
      have hx_nn := weightedL1NormNat_nonneg (fun j ↦ (hw j).le) x
      have hx'_nn := weightedL1NormNat_nonneg (fun j ↦ (hw j).le) x'
      linarith
    have hstep_finish : ∀ t ≤ M, |diff t| ≤ α → False := fun t _ hdiff_abs ↦ by
      have hsub_t := weightedL1NormNat_sub_of_le w (greedyShift_le x' t)
      obtain ⟨habs, hdiff_vec, hy_ne, hsupp_eq, hcard, _⟩ := greedyShift_props hdisj hxx' t
      set s := greedyShift x' t
      set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
      set y' : Fin d → ℕ := x' - s
      have hy_norm : weightedL1NormInt w y = weightedL1NormNat w (x + s) := by
        rw [← weightedL1NormNat_intAbsMulti, habs]
      have hy'_norm : weightedL1NormInt w (natToIntMulti y') = weightedL1NormNat w y' :=
        weightedL1NormInt_natToIntMulti w y'
      have hsum_yy' : weightedL1NormNat w y' + weightedL1NormNat w (x + s) =
          weightedL1NormNat w x + weightedL1NormNat w x' := by
        rw [hsub_t, weightedL1NormNat_add]; ring
      have hdiff_bounds := abs_le.mp hdiff_abs
      have hy_mem : y ∈ mirroredSet (simplexSet w u) := by
        rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_intAbsMulti, hy_norm]
        dsimp only [diff] at hdiff_bounds; linarith
      have hy'_mem : natToIntMulti y' ∈ mirroredSet (simplexSet w u) := by
        rw [natToIntMulti_mem_mirroredSet_iff, mem_simplexSet]
        dsimp only [diff] at hdiff_bounds; linarith
      have hα_yy' : α ≤ pairMaxWeight w y (natToIntMulti y') := by
        refine sup'_le_pairMaxWeight w hx'_supp ?_
        rw [intCoordSupport_natToIntMulti, hsupp_eq]
        exact Finset.subset_union_right
      have hcard_yy' : (intCoordSupport y ∩ intCoordSupport (natToIntMulti y')).card ≤ 1 := by
        rwa [← intCoordSupport_intAbsMulti, intCoordSupport_natToIntMulti]
      have hy_mod : dotProduct (natToIntMulti y') z ≡ dotProduct y z [ZMOD (n : ℤ)] :=
        dotProduct_sub_modEq_zero_iff.mp
          (by rw [hdiff_vec]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod)
      refine hcond y hy_mem (natToIntMulti y') hy'_mem hy_ne.symm ?_ (Or.inl hcard_yy') hy_mod
      rw [hy_norm, hy'_norm]
      exact hdiff_abs.trans hα_yy'
    rcases exists_nat_first_step P hPM with h0 | ⟨t, ht, hnt, hpt⟩
    · refine hstep_finish 0 (Nat.zero_le M) (abs_le.mpr ⟨?_, h0⟩)
      have hsubz : x' - 0 = x' := funext fun _ ↦ Nat.sub_zero _
      simp only [diff, greedyShift_zero, hsubz, add_zero]; linarith
    · obtain ⟨j₁, hj₁, hstep⟩ := greedyShift_weighted_step w x' ht
      have hwj₁ : w j₁ ≤ α := Finset.le_sup' w hj₁
      have hdiff_step : diff (t + 1) = diff t - 2 * w j₁ := by
        simp only [diff, weightedL1NormNat_sub_of_le w (greedyShift_le x' t),
          weightedL1NormNat_sub_of_le w (greedyShift_le x' (t + 1)), weightedL1NormNat_add, hstep]
        ring
      have hdt_gt : α < diff t := not_le.mp hnt
      exact hstep_finish (t + 1) (Nat.succ_le_of_lt ht) (abs_le.mpr ⟨by linarith, hpt⟩)

/-- Weighted-norm-difference characterization of Plan A admissibility on an anisotropic simplex
`\mathcal{S}_{w,u}` (`w > 0, 0 < n`): it suffices to verify non-collision on distinct pairs
`h, h' \in \mathcal{M}(\mathcal{S}_{w,u})` satisfying
`|\|h'\|_{w,\ell_1} - \|h\|_{w,\ell_1}| \le \alpha_{h,h'}`. -/
theorem isAdmissible_planA_simplexSet_iff_norm_diff_le {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) {u : ℝ} {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (simplexSet w u) n z ↔
      ∀ h ∈ mirroredSet (simplexSet w u), ∀ h' ∈ mirroredSet (simplexSet w u), h' ≠ h →
        |weightedL1NormInt w h' - weightedL1NormInt w h| ≤ pairMaxWeight w h h' →
        ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) :=
  ⟨fun hA h hh h' hh' hne _ ↦ hA.2 h' hh' h hh hne, fun hcond ↦
    (isAdmissible_planA_simplexSet_iff_norm_diff_le_support_le_one hw hn).mpr
      fun h hh h' hh' hne hdiff _ ↦ hcond h hh h' hh' hne hdiff⟩

/-! ### 4. Two-Dimensional Anisotropic Sharpness and Non-Vacuity Benchmarks -/

private def mirroredAnisotropicTwoThree : Finset (Fin 2 → ℤ) :=
  (mirroredFinset (blockFinset ![3, 1])).filter fun v ↦ (v 0).natAbs + 2 * (v 1).natAbs ≤ 3

private theorem mem_mirroredAnisotropicTwoThree_of_mem {h : Fin 2 → ℤ}
    (hh : h ∈ mirroredSet (simplexSet (![(1 : ℝ), 2]) 3)) :
    h ∈ mirroredAnisotropicTwoThree := by
  rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_def, Fin.sum_univ_two] at hh
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, intAbsMulti_apply] at hh
  have hcast : (1 : ℝ) * ((h 0).natAbs : ℝ) + 2 * ((h 1).natAbs : ℝ) =
      (((h 0).natAbs + 2 * (h 1).natAbs : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hh
  have hnat : (h 0).natAbs + 2 * (h 1).natAbs ≤ 3 := by exact_mod_cast hh
  refine Finset.mem_filter.mpr ⟨mem_mirroredFinset.mpr (mem_blockFinset.mpr ?_), hnat⟩
  exact Fin.forall_fin_two.mpr
    ⟨by simp only [intAbsMulti_apply, Matrix.cons_val_zero]; omega,
     by simp only [intAbsMulti_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩

/-- Sharpness of the high-sum disjunct in
`isAdmissible_planA_simplexSet_iff_norm_diff_le_support_le_one`: on `\mathcal{S}_{(1,2), 3}` with
`n = 14` and `z = (1, 6)`, no distinct pair in `\mathcal{M}(\mathcal{S}_{(1,2), 3})` with support
overlap at most `1` collides modulo `14`, yet `(14, (1, 6))` is not Plan A admissible because
`(1, 1)` and `(-1, -1)` collide on support `\{0, 1\}`. -/
theorem anisotropic_norm_diff_support_le_one_high_sum_counterexample :
    let Λ : Set (Fin 2 → ℕ) := simplexSet (![(1 : ℝ), 2]) 3
    let z : Fin 2 → ℤ := ![1, 6]
    (∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, h' ≠ h →
      (intCoordSupport h ∩ intCoordSupport h').card ≤ 1 →
      ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (14 : ℤ)])) ∧
    ¬ IsAdmissible .planA Λ 14 z := by
  dsimp only
  have hfin : ∀ h ∈ mirroredAnisotropicTwoThree, ∀ h' ∈ mirroredAnisotropicTwoThree, h' ≠ h →
      (intCoordSupport h ∩ intCoordSupport h').card ≤ 1 →
      ¬ (dotProduct h' ![1, 6] ≡ dotProduct h ![1, 6] [ZMOD (14 : ℤ)]) := by
    simp only [Int.ModEq]; decide
  refine ⟨fun h hh h' hh' hne hcard ↦
    hfin h (mem_mirroredAnisotropicTwoThree_of_mem hh)
      h' (mem_mirroredAnisotropicTwoThree_of_mem hh') hne hcard, fun hA ↦ ?_⟩
  have h1 : (![1, 1] : Fin 2 → ℤ) ∈ mirroredSet (simplexSet (![(1 : ℝ), 2]) 3) := by
    rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_def, Fin.sum_univ_two]; norm_num
  have h2 : (![-1, -1] : Fin 2 → ℤ) ∈ mirroredSet (simplexSet (![(1 : ℝ), 2]) 3) := by
    rw [mem_mirroredSet, mem_simplexSet, weightedL1NormNat_def, Fin.sum_univ_two]; norm_num
  exact hA.2 ![1, 1] h1 ![-1, -1] h2 (by decide) (by decide)

/-- Concrete 2D non-vacuity witness on the genuinely anisotropic simplex `\mathcal{S}_{(1,2), 3}`
(`w_0 = 1 \neq 2 = w_1`, `w_j \le 3`): the optimal odd modulus
`n = 13 = \#\mathcal{M}(\mathcal{S}_{(1,2), 3})` and generating vector `z = (1, 5)` are Plan A
admissible. -/
theorem isAdmissible_planA_anisotropic_two_dim_example :
    let w : Fin 2 → ℝ := ![1, 2]
    let u : ℝ := 3
    (∀ j, 0 < w j) ∧ w 0 ≠ w 1 ∧ (∀ j, w j ≤ u) ∧ Odd 13 ∧
      IsAdmissible .planA (simplexSet w u) 13 ![1, 5] := by
  dsimp only
  have hfin : ∀ h ∈ mirroredAnisotropicTwoThree, ∀ h' ∈ mirroredAnisotropicTwoThree, h ≠ h' →
      ¬ (dotProduct h ![1, 5] ≡ dotProduct h' ![1, 5] [ZMOD (13 : ℤ)]) := by
    simp only [Int.ModEq]; decide
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num,
    fun j ↦ by fin_cases j <;> norm_num, ⟨6, rfl⟩, by norm_num, fun h hh h' hh' hne ↦
      hfin h (mem_mirroredAnisotropicTwoThree_of_mem hh)
        h' (mem_mirroredAnisotropicTwoThree_of_mem hh') hne⟩

end Papers.arxiv_2406_10145
