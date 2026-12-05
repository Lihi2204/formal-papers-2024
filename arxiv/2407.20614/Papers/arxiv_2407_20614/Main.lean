module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "On cover-free
   families of finite vector spaces", arXiv:2407.20614, https://arxiv.org/abs/2407.20614, DOI:
   https://doi.org/10.1016/j.jcta.2025.106131. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20614.Equality
public import Papers.arxiv_2407_20614.SetBridge

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.HsiehMiddle

/-!
# Main Cover-Free Subspace Theorems, Boundary Regimes, and Repaired Subspace EKR

This module completes the formalization of *On cover-free families of finite vector spaces*
(`arXiv:2407.20614`), assembling the boundary-dimension remarks for sets and subspaces, the
Grassmannian-form Erdős–Ko–Rado theorem over finite division rings (including the repaired
sub-middle equality case $\dim_F V = 2k - 1$), the odd-uniformity reduction via external
direct-sum lifting into $F \times V$, the full main theorem on $k$-uniform cover-free subspace
families, and `[Nontrivial]` intended-domain attainment and strict-inequality witnesses over
$\mathbb{Z}/2\mathbb{Z}$:

- **Set and subspace boundary regimes**: for $k$-uniform set families on $X$, `#X = k` forces
  `#ℱ ≤ 1` with equality iff `ℱ = {X}`, while `#X = k + 1` forces `#ℱ ≤ 2` for cover-free families
  with equality iff `ℱ = {F, F'}` for distinct $k$-subsets satisfying `F ∪ F' = X` (attained
  whenever $1 \le k$); for $k$-uniform subspace families in $V$ with $\dim_F V = k$, `ℱ.card ≤ 1`
  with equality iff `ℱ = {⊤}`.
- **Grassmannian Erdős–Ko–Rado theorem and sub-middle repair**: piecewise upper bound on
  intersecting families $\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$ for $1 \le k$ and
  $2k - 1 \le \dim_F V$, exact star-or-hyperplane equality classification for $2k \le \dim_F V$,
  full-Grassmannian equality classification at $\dim_F V = 2k - 1$, and unified three-branch
  equality characterization across $2k - 1 \le \dim_F V$.
- **Main cover-free subspace theorem (even, odd, and unified forms)**: bundled cleared-denominator
  `ℕ` and exact real-division `ℝ` upper bounds and $q$-Steiner equality characterizations for
  $(2t)$-uniform cover-free families ($1 \le t$, $2t + 1 \le \dim_F V$), $(2t - 1)$-uniform
  cover-free families ($1 \le t$, $2t \le \dim_F V$) deduced via the $1$-dimensional lift into
  $F \times V$, and the unified parity-branching theorem for $1 \le k$ and
  $k + 1 \le \dim_F V$.
- **Intended-domain witnesses over $\mathbb{Z}/2\mathbb{Z}$**: joint even-rank attainment
  ($|\mathcal{F}| = 7$) and strict inequality ($|\mathcal{F}| = 5 < 7$) on
  $(\mathbb{Z}/2\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})^2$ ($k = 2, t = 1, n = 4$); odd-rank
  attainment ($|\mathcal{F}| = 7$) on $(\mathbb{Z}/2\mathbb{Z})^3$ ($k = 1, t = 1, n = 3$); and
  higher-rank $t = 2$ non-attainment on $(\mathbb{Z}/2\mathbb{Z})^5$ ($k = 4, t = 2, n = 5$), where
  $\binom{3}{2}_2 = 7 \mid 35 = \binom{4}{2}_2$ yet every $4$-uniform cover-free family satisfies
  $|\mathcal{F}| < 5$.

## Main declarations

- `card_le_one_of_subset_powersetCard_of_card_eq`,
  `card_eq_one_iff_eq_singleton_of_subset_powersetCard_of_card_eq`,
  `card_le_two_of_subset_powersetCard_of_card_eq_succ`,
  `card_eq_two_iff_of_subset_powersetCard_of_card_eq_succ`,
  `card_le_two_and_eq_iff_of_subset_powersetCard_of_card_eq_succ`,
  `exists_card_eq_two_of_card_eq_succ`: set cover-free boundary regimes `#X = k` and
  `#X = k + 1`.
- `card_le_one_of_subset_grassmannian_of_finrank_eq`,
  `card_eq_one_iff_eq_singleton_top_of_subset_grassmannian`: subspace boundary regime
  $\dim_F V = k$.
- `card_le_ekr_bound_of_subset_grassmannian`,
  `card_eq_qBinom_pred_iff_of_subset_grassmannian`,
  `card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one`,
  `card_eq_ekr_bound_iff_of_subset_grassmannian`: piecewise $q$-Erdős–Ko–Rado bound and
  repaired equality classifications in `grassmannian` vocabulary.
- `subspace_coverFree_even_nat_image`, `subspace_coverFree_even_nat`,
  `subspace_coverFree_even_real_image`, `subspace_coverFree_even_real`:
  bundled even-uniformity ($k = 2t$) cover-free upper bounds and $q$-Steiner cone characterizations.
- `card_mul_qBinom_le_of_odd_isSubspaceCoverFree`,
  `card_cast_real_le_div_of_odd_isSubspaceCoverFree`,
  `card_mul_qBinom_eq_iff_isQSteinerSystem`,
  `card_cast_real_eq_div_iff_isQSteinerSystem`,
  `odd_extremal_iff_isQSteinerSystem`,
  `subspace_coverFree_odd_nat`, `subspace_coverFree_odd_real`:
  odd-uniformity ($k = 2t - 1$) cover-free upper bounds and $q$-Steiner characterizations.
- `subspace_coverFree_main_nat`, `subspace_coverFree_main_real`,
  `subspace_coverFree_main`: unified $k$-uniform cover-free subspace theorems.
- `exists_even_attainment_and_strict_lt_four_zmod_two`,
  `exists_odd_attainment_fin_three_zmod_two`,
  `exists_four_uniform_and_card_lt_five_fin_five_zmod_two`: `[Nontrivial]`
  intended-domain witnesses over $\mathbb{Z}/2\mathbb{Z}$.

## Source correspondence

- `main.tex`:
  - Section 1 (`line 67`): boundary remarks for $k$-uniform cover-free set families at $n = k$
    (`card_le_one_of_subset_powersetCard_of_card_eq`,
    `card_eq_one_iff_eq_singleton_of_subset_powersetCard_of_card_eq`) and $n = k + 1$
    (`card_le_two_of_subset_powersetCard_of_card_eq_succ`,
    `card_eq_two_iff_of_subset_powersetCard_of_card_eq_succ`,
    `card_le_two_and_eq_iff_of_subset_powersetCard_of_card_eq_succ`,
    `exists_card_eq_two_of_card_eq_succ`).
  - Section 1 (`line 120`): boundary remark $|\mathcal{F}| \le 1$ when $n = k$ for subspace families
    (`card_le_one_of_subset_grassmannian_of_finrank_eq`,
    `card_eq_one_iff_eq_singleton_top_of_subset_grassmannian`).
  - Theorem 1.2 (`\label{vsc}`, `lines 133–147` and proof completion `lines 1223–1225`) and
    Remark 1.5 (`\label{rm}`, `lines 213–215`): part (i) ($k = 2t$) is
    `subspace_coverFree_even_real_image`, `subspace_coverFree_even_real`,
    `subspace_coverFree_even_nat_image`, and `subspace_coverFree_even_nat`;
    part (ii) ($k = 2t - 1$) via Remark 1.5 is
    `card_mul_qBinom_le_of_odd_isSubspaceCoverFree`,
    `card_cast_real_le_div_of_odd_isSubspaceCoverFree`,
    `card_mul_qBinom_eq_iff_isQSteinerSystem`,
    `card_cast_real_eq_div_iff_isQSteinerSystem`,
    `odd_extremal_iff_isQSteinerSystem`, `subspace_coverFree_odd_nat`, and
    `subspace_coverFree_odd_real`; the unified theorem is
    `subspace_coverFree_main_real`, `subspace_coverFree_main_nat`, and
    `subspace_coverFree_main`.
  - Section 2, Theorem 2.1 (`\label{EKR}`, `lines 228–244`): piecewise upper bound is
    `card_le_ekr_bound_of_subset_grassmannian`; equality for $n \ge 2k$ (clauses (i)–(ii))
    is `card_eq_qBinom_pred_iff_of_subset_grassmannian`; repaired equality at
    $n = 2k - 1$ is `card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one`; unified
    repaired equality across $n \ge 2k - 1$ is
    `card_eq_ekr_bound_iff_of_subset_grassmannian`.

## Formalization Notes

1. **Theorem 2.1 (`\label{EKR}`, `main.tex` lines 239–243) — omitted $n = 2k - 1$ equality branch**:
   `main.tex` states the piecewise bound $|\mathcal{H}| \le \binom{n - 1}{k - 1}_q$ for $n \ge 2k$
   and $|\mathcal{H}| \le \binom{2k - 1}{k}_q$ for $2k - 1 \le n \le 2k$, and asserts that equality
   holds if and only if either (i) $n > 2k$ and $\mathcal{H}$ is a line star, or (ii) $n = 2k$ and
   $\mathcal{H}$ is a line star or a hyperplane co-star $\left[Y \atop k\right]$. At the lower
   endpoint $n = 2k - 1$, every $k$-uniform family is intersecting by dimension counting and the
   full Grassmannian $\mathcal{H} = \left[V \atop k\right]$ attains $|\mathcal{H}| =
   \binom{2k - 1}{k}_q$ while neither $n > 2k$ nor $n = 2k$ holds (certified by the concrete
   counterexample `ekr_middle_minus_one_equality_counterexample_zmod_two` in
   `Papers.arxiv-2407.20614.Shadows` at $q = 2, k = 2, n = 3$). Here
   `card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one` characterizes equality at
   $\dim_F V = 2k - 1$ (`ℋ = grassmannian F V k`), and
   `card_eq_ekr_bound_iff_of_subset_grassmannian` gives the complete repaired three-branch
   characterization across all $\dim_F V \ge 2k - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614

section SetPart
open Finset

/-! ### 1. Boundary Regimes for Uniform Cover-Free Set Families (`main.tex` Line 67) -/

section SetBoundaryEqual

variable {α : Type*}

/-- Any subfamily `ℱ ⊆ X.powersetCard k` on a ground set of size `#X = k` has `#ℱ ≤ 1`. -/
theorem card_le_one_of_subset_powersetCard_of_card_eq {X : Finset α} {k : ℕ}
    {ℱ : Finset (Finset α)} (hX : #X = k) (hsub : ℱ ⊆ X.powersetCard k) : #ℱ ≤ 1 := by
  subst hX
  exact (card_le_card (hsub.trans (powersetCard_self X).le)).trans (card_singleton X).le

/-- For `ℱ ⊆ X.powersetCard k` with `#X = k`, `#ℱ = 1` holds if and only if `ℱ = {X}`. -/
theorem card_eq_one_iff_eq_singleton_of_subset_powersetCard_of_card_eq {X : Finset α} {k : ℕ}
    {ℱ : Finset (Finset α)} (hX : #X = k) (hsub : ℱ ⊆ X.powersetCard k) :
    #ℱ = 1 ↔ ℱ = {X} := by
  subst hX
  refine ⟨fun hcard ↦ ?_, fun hEq ↦ hEq ▸ card_singleton X⟩
  obtain ⟨F, rfl⟩ := card_eq_one.mp hcard
  have hFX : F ∈ ({X} : Finset (Finset α)) :=
    powersetCard_self X ▸ hsub (mem_singleton_self F)
  rw [mem_singleton.mp hFX]

end SetBoundaryEqual

section SetBoundarySucc

variable {α : Type*} [DecidableEq α]

private lemma union_eq_of_mem_powersetCard_of_ne {X F₁ F₂ : Finset α} {k : ℕ}
    (hX : #X = k + 1) (h₁ : F₁ ∈ X.powersetCard k) (h₂ : F₂ ∈ X.powersetCard k)
    (hne : F₁ ≠ F₂) : F₁ ∪ F₂ = X := by
  rcases mem_powersetCard.mp h₁ with ⟨h₁X, h₁card⟩
  rcases mem_powersetCard.mp h₂ with ⟨h₂X, h₂card⟩
  have hlt : k < #(F₁ ∪ F₂) := by
    by_contra! hle
    have hEq₁ : F₁ = F₁ ∪ F₂ := eq_of_subset_of_card_le subset_union_left (h₁card.symm ▸ hle)
    have hsub₂₁ : F₂ ⊆ F₁ := hEq₁.symm ▸ subset_union_right
    exact hne (eq_of_subset_of_card_le hsub₂₁ (by omega)).symm
  exact eq_of_subset_of_card_le (union_subset h₁X h₂X) (by omega)

/-- Any subfamily `ℱ ⊆ X.powersetCard k` on `#X = k + 1` having no three pairwise distinct members
with `F₀ ⊆ F₁ ∪ F₂` satisfies `#ℱ ≤ 2`. -/
theorem card_le_two_of_subset_powersetCard_of_card_eq_succ {X : Finset α} {k : ℕ}
    (hX : #X = k + 1) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k)
    (hcf : ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂) :
    #ℱ ≤ 2 := by
  by_contra! hgt
  obtain ⟨F₀, F₁, F₂, h₀, h₁, h₂, h01, h02, h12⟩ := two_lt_card_iff.mp hgt
  have hunion : F₁ ∪ F₂ = X :=
    union_eq_of_mem_powersetCard_of_ne hX (hsub h₁) (hsub h₂) h12
  exact hcf F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 h12 (hunion ▸ (mem_powersetCard.mp (hsub h₀)).1)

/-- For `ℱ ⊆ X.powersetCard k` on `#X = k + 1`, `#ℱ = 2` holds iff `ℱ = {F, F'}` for distinct
`k`-subsets `F, F'` of `X` satisfying `F ∪ F' = X`. -/
theorem card_eq_two_iff_of_subset_powersetCard_of_card_eq_succ {X : Finset α} {k : ℕ}
    (hX : #X = k + 1) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k) :
    #ℱ = 2 ↔ ∃ F ∈ X.powersetCard k, ∃ F' ∈ X.powersetCard k,
      F ≠ F' ∧ F ∪ F' = X ∧ ℱ = {F, F'} := by
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨F, F', hne, rfl⟩ := card_eq_two.mp hcard
    have hF : F ∈ X.powersetCard k := hsub (mem_insert_self F {F'})
    have hF' : F' ∈ X.powersetCard k := hsub (mem_insert_of_mem (mem_singleton_self F'))
    exact ⟨F, hF, F', hF', hne, union_eq_of_mem_powersetCard_of_ne hX hF hF' hne, rfl⟩
  · rintro ⟨F, _, F', _, hne, -, rfl⟩
    exact card_pair hne

/-- Bundled upper bound and equality characterization for `k`-uniform cover-free set families on a
ground set of size `#X = k + 1`. -/
theorem card_le_two_and_eq_iff_of_subset_powersetCard_of_card_eq_succ {X : Finset α} {k : ℕ}
    (hX : #X = k + 1) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k)
    (hcf : ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂) :
    #ℱ ≤ 2 ∧ (#ℱ = 2 ↔ ∃ F ∈ X.powersetCard k, ∃ F' ∈ X.powersetCard k,
      F ≠ F' ∧ F ∪ F' = X ∧ ℱ = {F, F'}) :=
  ⟨card_le_two_of_subset_powersetCard_of_card_eq_succ hX hsub hcf,
    card_eq_two_iff_of_subset_powersetCard_of_card_eq_succ hX hsub⟩

/-- Whenever `1 ≤ k` and `#X = k + 1`, the upper bound `#ℱ ≤ 2` is attained by a `2`-element
`k`-uniform cover-free family `{F, F'}` with `F ∪ F' = X`. -/
theorem exists_card_eq_two_of_card_eq_succ {X : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hX : #X = k + 1) :
    ∃ ℱ ⊆ X.powersetCard k,
      (∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂) ∧
      #ℱ = 2 := by
  have hcard_pc : 1 < #(X.powersetCard k) := by
    rw [card_powersetCard, hX, Nat.choose_succ_self_right]
    omega
  obtain ⟨F, hF, F', hF', hne⟩ := one_lt_card.mp hcard_pc
  refine ⟨{F, F'}, ?_, ?_, card_pair hne⟩
  · intro G hG
    rcases mem_insert.mp hG with rfl | hG'
    · exact hF
    · exact mem_singleton.mp hG' ▸ hF'
  · intro F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 h12 _
    have hsub3 : ({F₀, F₁, F₂} : Finset (Finset α)) ⊆ {F, F'} := by
      intro G hG; simp only [mem_insert, mem_singleton] at hG
      rcases hG with rfl | rfl | rfl <;> assumption
    have h3 : #({F₀, F₁, F₂} : Finset (Finset α)) = 3 := by
      rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
    have hle := card_le_card hsub3
    rw [h3, card_pair hne] at hle
    omega

end SetBoundarySucc

end SetPart

section SubspacePart
open Submodule

/-! ### 2. Boundary Regime for Uniform Subspace Families (`main.tex` Line 120) -/

section SubspaceBoundaryRemarks

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- When $\dim_F V = k$, every subfamily `ℱ ⊆ grassmannian F V k` satisfies `ℱ.card ≤ 1`. -/
theorem card_le_one_of_subset_grassmannian_of_finrank_eq {k : ℕ}
    (hn : Module.finrank F V = k) {ℱ : Finset (Submodule F V)}
    (hℱ : ℱ ⊆ grassmannian F V k) : ℱ.card ≤ 1 := by
  subst hn
  exact (Finset.card_le_card (hℱ.trans (grassmannian_self (F := F) (V := V)).le)).trans
    (Finset.card_singleton ⊤).le

/-- When $\dim_F V = k$, a subfamily `ℱ ⊆ grassmannian F V k` has `ℱ.card = 1` iff `ℱ = {⊤}`. -/
theorem card_eq_one_iff_eq_singleton_top_of_subset_grassmannian {k : ℕ}
    (hn : Module.finrank F V = k) {ℱ : Finset (Submodule F V)}
    (hℱ : ℱ ⊆ grassmannian F V k) : ℱ.card = 1 ↔ ℱ = {⊤} := by
  subst hn
  refine ⟨fun hcard ↦ ?_, fun hEq ↦ hEq ▸ Finset.card_singleton ⊤⟩
  obtain ⟨W, rfl⟩ := Finset.card_eq_one.mp hcard
  have hW : W ∈ ({⊤} : Finset (Submodule F V)) :=
    grassmannian_self (F := F) (V := V) ▸ hℱ (Finset.mem_singleton_self W)
  rw [Finset.mem_singleton.mp hW]

end SubspaceBoundaryRemarks

/-! ### 3. Grassmannian Erdős–Ko–Rado Theorem and Sub-Middle Repair -/

section SubspaceEKR

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Piecewise $q$-Erdős–Ko–Rado upper bound for intersecting $k$-uniform families
`ℋ ⊆ grassmannian F V k` when $1 \le k$ and $2k - 1 \le \dim_F V$. -/
theorem card_le_ekr_bound_of_subset_grassmannian {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k - 1 ≤ Module.finrank F V) {ℋ : Finset (Submodule F V)}
    (hℋ_unif : ℋ ⊆ grassmannian F V k)
    (hℋ_int : IsIntersectingFamily (ℋ : Set (Submodule F V))) :
    ℋ.card ≤ if 2 * k ≤ Module.finrank F V then
        qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)
      else qBinom (Nat.card F) (2 * k - 1) k := by
  have hsz : ∀ ⦃A⦄, A ∈ ℋ → Module.finrank F A = k :=
    fun _ hA ↦ mem_grassmannian_iff.mp (hℋ_unif hA)
  split_ifs with h2k
  · rw [← Nat.card_eq_finsetCard]
    exact natCard_le_qBinom_pred_of_isIntersectingFamily hk h2k
      (fun A hA ↦ hsz (Finset.mem_coe.mp hA)) hℋ_int
  · exact card_le_qBinom_of_finrank_eq_two_mul_sub_one (by omega) hsz

/-- Exact equality classification in the $q$-Erdős–Ko–Rado bound for $2k \le \dim_F V$: an
intersecting family `ℋ ⊆ grassmannian F V k` ($1 \le k$) attains
$\binom{\dim_F V - 1}{k - 1}_{|F|}$ iff either `ℋ = containingSubspaces E k` for some line
`E ∈ grassmannian F V 1`, or $\dim_F V = 2k$ and `ℋ = grassmannianLe Y k` for some hyperplane
`Y ∈ grassmannian F V (2 * k - 1)`. -/
theorem card_eq_qBinom_pred_iff_of_subset_grassmannian {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℋ : Finset (Submodule F V)}
    (hℋ_unif : ℋ ⊆ grassmannian F V k)
    (hℋ_int : IsIntersectingFamily (ℋ : Set (Submodule F V))) :
    ℋ.card = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      (∃ E ∈ grassmannian F V 1, ℋ = containingSubspaces E k) ∨
        (Module.finrank F V = 2 * k ∧
          ∃ Y ∈ grassmannian F V (2 * k - 1), ℋ = grassmannianLe Y k) := by
  have hsz : ∀ ⦃A⦄, A ∈ ℋ → Module.finrank F A = k :=
    fun _ hA ↦ mem_grassmannian_iff.mp (hℋ_unif hA)
  rw [card_eq_qBinom_pred_iff_of_two_mul_le hk h2k hsz hℋ_int]
  refine or_congr ?_ (and_congr_right fun _ ↦ ?_)
  · refine ⟨fun ⟨E, hEdim, hiff⟩ ↦ ⟨E, mem_grassmannian_iff.mpr hEdim, ?_⟩,
      fun ⟨E, hEg, hEq⟩ ↦ ⟨E, mem_grassmannian_iff.mp hEg, fun A ↦ ?_⟩⟩
    · ext A; rw [hiff A, mem_containingSubspaces_iff]
    · rw [hEq, mem_containingSubspaces_iff]
  · refine ⟨fun ⟨Y, hYdim, hiff⟩ ↦ ⟨Y, mem_grassmannian_iff.mpr hYdim, ?_⟩,
      fun ⟨Y, hYg, hEq⟩ ↦ ⟨Y, mem_grassmannian_iff.mp hYg, fun A ↦ ?_⟩⟩
    · ext A; rw [hiff A, mem_grassmannianLe_iff]
    · rw [hEq, mem_grassmannianLe_iff]

/-- Sub-middle equality classification at $\dim_F V = 2k - 1$: a $k$-uniform family
`ℋ ⊆ grassmannian F V k` attains $\binom{2k - 1}{k}_{|F|}$ iff `ℋ = grassmannian F V k`. -/
theorem card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one {k : ℕ}
    (hdim : Module.finrank F V = 2 * k - 1) {ℋ : Finset (Submodule F V)}
    (hℋ_unif : ℋ ⊆ grassmannian F V k) :
    ℋ.card = qBinom (Nat.card F) (2 * k - 1) k ↔ ℋ = grassmannian F V k := by
  rw [card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one hdim
    (fun _ hA ↦ mem_grassmannian_iff.mp (hℋ_unif hA)), Finset.ext_iff]
  simp only [mem_grassmannian_iff]

/-- Unified three-branch equality characterization for intersecting $k$-uniform subspace families
across the entire regime $1 \le k$ and $2k - 1 \le \dim_F V$, including the sub-middle case
$\dim_F V = 2k - 1$. -/
theorem card_eq_ekr_bound_iff_of_subset_grassmannian {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k - 1 ≤ Module.finrank F V) {ℋ : Finset (Submodule F V)}
    (hℋ_unif : ℋ ⊆ grassmannian F V k)
    (hℋ_int : IsIntersectingFamily (ℋ : Set (Submodule F V))) :
    ℋ.card = (if 2 * k ≤ Module.finrank F V then
        qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)
      else qBinom (Nat.card F) (2 * k - 1) k) ↔
      (2 * k < Module.finrank F V ∧ ∃ E ∈ grassmannian F V 1, ℋ = containingSubspaces E k) ∨
      (Module.finrank F V = 2 * k ∧
        ((∃ E ∈ grassmannian F V 1, ℋ = containingSubspaces E k) ∨
          (∃ Y ∈ grassmannian F V (2 * k - 1), ℋ = grassmannianLe Y k))) ∨
      (Module.finrank F V = 2 * k - 1 ∧ ℋ = grassmannian F V k) := by
  split_ifs with h2k
  · rw [card_eq_qBinom_pred_iff_of_subset_grassmannian hk h2k hℋ_unif hℋ_int]
    rcases lt_or_eq_of_le h2k with hlt | heq
    · have hne_mid : Module.finrank F V ≠ 2 * k := by omega
      have hne_sub : Module.finrank F V ≠ 2 * k - 1 := by omega
      exact ⟨fun h ↦ h.elim (fun hE ↦ Or.inl ⟨hlt, hE⟩) (fun ⟨hm, _⟩ ↦ absurd hm hne_mid),
        fun h ↦ h.elim (fun ⟨_, hE⟩ ↦ Or.inl hE) fun h' ↦
          h'.elim (fun ⟨hm, _⟩ ↦ absurd hm hne_mid) (fun ⟨hs, _⟩ ↦ absurd hs hne_sub)⟩
    · have hdim : Module.finrank F V = 2 * k := heq.symm
      have hnot_lt : ¬ (2 * k < Module.finrank F V) := by omega
      have hne_sub : Module.finrank F V ≠ 2 * k - 1 := by omega
      exact ⟨fun h ↦ Or.inr (Or.inl ⟨hdim, h.elim Or.inl fun ⟨_, hY⟩ ↦ Or.inr hY⟩),
        fun h ↦ h.elim (fun ⟨hl, _⟩ ↦ absurd hl hnot_lt) fun h' ↦
          h'.elim (fun ⟨_, hEY⟩ ↦ hEY.elim Or.inl fun hY ↦ Or.inr ⟨hdim, hY⟩)
            (fun ⟨hs, _⟩ ↦ absurd hs hne_sub)⟩
  · have hdim : Module.finrank F V = 2 * k - 1 := by omega
    have hnot_lt : ¬ (2 * k < Module.finrank F V) := by omega
    have hne_mid : Module.finrank F V ≠ 2 * k := by omega
    rw [card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one hdim hℋ_unif]
    exact ⟨fun hG ↦ Or.inr (Or.inr ⟨hdim, hG⟩),
      fun h ↦ h.elim (fun ⟨hl, _⟩ ↦ absurd hl hnot_lt) fun h' ↦
        h'.elim (fun ⟨hm, _⟩ ↦ absurd hm hne_mid) And.right⟩

end SubspaceEKR

/-! ### 4. Main Cover-Free Subspace Theorems: Even, Odd, and Unified -/

section MainTheorem

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Bundled cleared-denominator `Finset.image` upper bound and equality characterization for
$(2t)$-uniform cover-free subspace families ($1 \le t$, $2t + 1 \le \dim_F V$). -/
theorem subspace_coverFree_even_nat_image [DecidableEq (Submodule F V)]
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
        qBinom (Nat.card F) (Module.finrank F V - 1) t ∧
      (ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
          qBinom (Nat.card F) (Module.finrank F V - 1) t ↔
        ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
          ∃ 𝒮 : Finset (Submodule F V),
            IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
              ℱ = 𝒮.image (fun S ↦ E ⊔ S)) :=
  ⟨card_mul_qBinom_le_of_even_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image ht hn hℱ_unif hℱ⟩

/-- `DecidableEq`-free bundled cleared-denominator upper bound and equality characterization for
$(2t)$-uniform cover-free subspace families ($1 \le t$, $2t + 1 \le \dim_F V$). -/
theorem subspace_coverFree_even_nat
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
        qBinom (Nat.card F) (Module.finrank F V - 1) t ∧
      (ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
          qBinom (Nat.card F) (Module.finrank F V - 1) t ↔
        ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
          ∃ 𝒮 : Finset (Submodule F V),
            IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
              ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, F₀ = E ⊔ S) :=
  ⟨card_mul_qBinom_le_of_even_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn ht hn hℱ_unif hℱ⟩

/-- Bundled exact real-division `Finset.image` upper bound and equality characterization for
$(2t)$-uniform cover-free subspace families ($1 \le t$, $2t + 1 \le \dim_F V$). -/
theorem subspace_coverFree_even_real_image [DecidableEq (Submodule F V)]
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
      ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
        ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
          ∃ 𝒮 : Finset (Submodule F V),
            IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
              ℱ = 𝒮.image (fun S ↦ E ⊔ S)) :=
  ⟨card_cast_real_le_div_of_even_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_cast_real_eq_div_iff_exists_isQSteinerSystemOn_image ht hn hℱ_unif hℱ⟩

/-- `DecidableEq`-free bundled exact real-division upper bound and equality characterization for
$(2t)$-uniform cover-free subspace families ($1 \le t$, $2t + 1 \le \dim_F V$). -/
theorem subspace_coverFree_even_real
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
      ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
        ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
          ∃ 𝒮 : Finset (Submodule F V),
            IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
              ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, F₀ = E ⊔ S) :=
  ⟨card_cast_real_le_div_of_even_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_cast_real_eq_div_iff_exists_isQSteinerSystemOn ht hn hℱ_unif hℱ⟩

/-- Cleared-denominator upper bound on $(2t - 1)$-uniform cover-free subspace families ($1 \le t$,
$2t \le \dim_F V$): $|\mathcal{F}| \cdot \binom{2t - 1}{t}_{|F|} \le \binom{\dim_F V}{t}_{|F|}$. -/
theorem card_mul_qBinom_le_of_odd_isSubspaceCoverFree
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1)) (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
      qBinom (Nat.card F) (Module.finrank F V) t := by
  classical
  let ℱ' : Finset (Submodule F (F × V)) :=
    ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V))
  have hℱ'_unif : ℱ' ⊆ grassmannian F (F × V) (2 * t) := by
    have h := image_inl_sup_map_inr_subset_grassmannian hℱ_unif
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)] at h
  have hℱ'_cf : IsSubspaceCoverFree ℱ' :=
    (isSubspaceCoverFree_image_inl_sup_map_inr_iff ℱ).mpr hℱ
  have hdimFV : Module.finrank F (F × V) = 1 + Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hle := card_mul_qBinom_le_of_even_isSubspaceCoverFree ht (by omega) hℱ'_unif hℱ'_cf
  have hsub1 : Module.finrank F (F × V) - 1 = Module.finrank F V := by omega
  rwa [card_image_inl_sup_map_inr ℱ, hsub1] at hle

/-- Exact real-division upper bound on $(2t - 1)$-uniform cover-free subspace families ($1 \le t$,
$2t \le \dim_F V$): $|\mathcal{F}| \le \binom{\dim_F V}{t}_{|F|} / \binom{2t - 1}{t}_{|F|}$. -/
theorem card_cast_real_le_div_of_odd_isSubspaceCoverFree
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1)) (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
      (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
  rw [le_div_iff₀ (qBinom_pos (Nat.cast_nonneg _) (by omega : t ≤ 2 * t - 1)),
    ← qBinom_natCast, ← qBinom_natCast]
  exact_mod_cast card_mul_qBinom_le_of_odd_isSubspaceCoverFree ht hn hℱ_unif hℱ

/-- Necessary and sufficient cleared-denominator equality characterization for $(2t - 1)$-uniform
cover-free subspace families ($1 \le t$, $2t \le \dim_F V$): equality holds iff `ℱ` is an ambient
$q$-Steiner system $S_{|F|}(t, 2t - 1, \dim_F V)$ on $V$. -/
theorem card_mul_qBinom_eq_iff_isQSteinerSystem
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1)) (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
        qBinom (Nat.card F) (Module.finrank F V) t ↔
      IsQSteinerSystem t (2 * t - 1) ℱ := by
  refine ⟨fun hEq ↦ ?_, fun h𝒮 ↦ h𝒮.card_mul_qBinom_eq⟩
  classical
  let ℱ' : Finset (Submodule F (F × V)) :=
    ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V))
  have hℱ'_unif : ℱ' ⊆ grassmannian F (F × V) (2 * t) := by
    have h := image_inl_sup_map_inr_subset_grassmannian hℱ_unif
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)] at h
  have hℱ'_cf : IsSubspaceCoverFree ℱ' :=
    (isSubspaceCoverFree_image_inl_sup_map_inr_iff ℱ).mpr hℱ
  have hdimFV : Module.finrank F (F × V) = 1 + Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hEq' : ℱ'.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F (F × V) - 1) t := by
    have hsub1 : Module.finrank F (F × V) - 1 = Module.finrank F V := by omega
    rwa [card_image_inl_sup_map_inr ℱ, hsub1]
  obtain ⟨E₁, hE₁g, W₁, -, 𝒮, hcompl, h𝒮, himg⟩ :=
    (card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image ht (by omega) hℱ'_unif hℱ'_cf).mp hEq'
  exact isQSteinerSystem_of_image_inl_sup_map_inr_eq hℱ_unif
    (mem_grassmannian_iff.mp hE₁g) hcompl h𝒮 himg

/-- Necessary and sufficient exact real-division equality characterization for $(2t - 1)$-uniform
cover-free subspace families ($1 \le t$, $2t \le \dim_F V$): equality holds iff `ℱ` is an ambient
$q$-Steiner system $S_{|F|}(t, 2t - 1, \dim_F V)$ on $V$. -/
theorem card_cast_real_eq_div_iff_isQSteinerSystem
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1)) (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
      IsQSteinerSystem t (2 * t - 1) ℱ := by
  rw [eq_div_iff (qBinom_pos (Nat.cast_nonneg _) (by omega : t ≤ 2 * t - 1)).ne',
    ← qBinom_natCast, ← qBinom_natCast, ← Nat.cast_mul, Nat.cast_inj]
  exact card_mul_qBinom_eq_iff_isQSteinerSystem ht hn hℱ_unif hℱ

/-- Bundled necessary and sufficient characterization of $(2t - 1)$-uniform cover-free subspace
families of extremal size ($1 \le t$, $2t \le \dim_F V$). -/
theorem odd_extremal_iff_isQSteinerSystem
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V) :
    (ℱ ⊆ grassmannian F V (2 * t - 1) ∧ IsSubspaceCoverFree ℱ ∧
        ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
          qBinom (Nat.card F) (Module.finrank F V) t) ↔
      IsQSteinerSystem t (2 * t - 1) ℱ :=
  ⟨fun ⟨hℱ_unif, hℱ, hEq⟩ ↦
    (card_mul_qBinom_eq_iff_isQSteinerSystem ht hn hℱ_unif hℱ).mp hEq,
    fun h𝒮 ↦ ⟨(isQSteinerSystem_iff.mp h𝒮).2.2.2.1, h𝒮.isSubspaceCoverFree,
      h𝒮.card_mul_qBinom_eq⟩⟩

/-- Bundled cleared-denominator upper bound and $q$-Steiner equality characterization for
$(2t - 1)$-uniform cover-free subspace families ($1 \le t$, $2t \le \dim_F V$). -/
theorem subspace_coverFree_odd_nat
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1))
    (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
        qBinom (Nat.card F) (Module.finrank F V) t ∧
      (ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
          qBinom (Nat.card F) (Module.finrank F V) t ↔
        IsQSteinerSystem t (2 * t - 1) ℱ) :=
  ⟨card_mul_qBinom_le_of_odd_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_mul_qBinom_eq_iff_isQSteinerSystem ht hn hℱ_unif hℱ⟩

/-- Bundled exact real-division upper bound and $q$-Steiner equality characterization for
$(2t - 1)$-uniform cover-free subspace families ($1 \le t$, $2t \le \dim_F V$). -/
theorem subspace_coverFree_odd_real
    {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t - 1))
    (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
      ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
        IsQSteinerSystem t (2 * t - 1) ℱ) :=
  ⟨card_cast_real_le_div_of_odd_isSubspaceCoverFree ht hn hℱ_unif hℱ,
    card_cast_real_eq_div_iff_isQSteinerSystem ht hn hℱ_unif hℱ⟩

/-- Unified cleared-denominator `Finset.image` main theorem on $k$-uniform cover-free subspace
families ($1 \le k$, $k + 1 \le \dim_F V$) across both even ($k = 2t$) and odd ($k = 2t - 1$)
uniformities. -/
theorem subspace_coverFree_main_nat [DecidableEq (Submodule F V)]
    {k t : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V k)
    (hℱ : IsSubspaceCoverFree ℱ) :
    (k = 2 * t →
      ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
          qBinom (Nat.card F) (Module.finrank F V - 1) t ∧
        (ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
            qBinom (Nat.card F) (Module.finrank F V - 1) t ↔
          ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
            ∃ 𝒮 : Finset (Submodule F V),
              IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
                ℱ = 𝒮.image (fun S ↦ E ⊔ S))) ∧
    (k = 2 * t - 1 →
      ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
          qBinom (Nat.card F) (Module.finrank F V) t ∧
        (ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
            qBinom (Nat.card F) (Module.finrank F V) t ↔
          IsQSteinerSystem t (2 * t - 1) ℱ)) := by
  refine ⟨fun hk_even ↦ ?_, fun hk_odd ↦ ?_⟩
  · subst hk_even
    exact subspace_coverFree_even_nat_image (by omega) hn hℱ_unif hℱ
  · subst hk_odd
    exact subspace_coverFree_odd_nat (by omega) (by omega) hℱ_unif hℱ

/-- Unified exact real-division `Finset.image` main theorem on $k$-uniform cover-free subspace
families ($1 \le k$, $k + 1 \le \dim_F V$) across both even ($k = 2t$) and odd ($k = 2t - 1$)
uniformities. -/
theorem subspace_coverFree_main_real [DecidableEq (Submodule F V)]
    {k t : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V k)
    (hℱ : IsSubspaceCoverFree ℱ) :
    (k = 2 * t →
      (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
        ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
            (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
          ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
            ∃ 𝒮 : Finset (Submodule F V),
              IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
                ℱ = 𝒮.image (fun S ↦ E ⊔ S))) ∧
    (k = 2 * t - 1 →
      (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
        ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
            (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
          IsQSteinerSystem t (2 * t - 1) ℱ)) := by
  refine ⟨fun hk_even ↦ ?_, fun hk_odd ↦ ?_⟩
  · subst hk_even
    exact subspace_coverFree_even_real_image (by omega) hn hℱ_unif hℱ
  · subst hk_odd
    exact subspace_coverFree_odd_real (by omega) (by omega) hℱ_unif hℱ

/-- `DecidableEq`-free unified exact real-division main theorem on $k$-uniform cover-free subspace
families ($1 \le k$, $k + 1 \le \dim_F V$) across both even ($k = 2t$) and odd ($k = 2t - 1$)
uniformities. -/
theorem subspace_coverFree_main
    {k t : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V k)
    (hℱ : IsSubspaceCoverFree ℱ) :
    (k = 2 * t →
      (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
        ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
            (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
          ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
            ∃ 𝒮 : Finset (Submodule F V),
              IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
                ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, F₀ = E ⊔ S)) ∧
    (k = 2 * t - 1 →
      (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ∧
        ((ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) /
            (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
          IsQSteinerSystem t (2 * t - 1) ℱ)) := by
  refine ⟨fun hk_even ↦ ?_, fun hk_odd ↦ ?_⟩
  · subst hk_even
    exact subspace_coverFree_even_real (by omega) hn hℱ_unif hℱ
  · subst hk_odd
    exact subspace_coverFree_odd_real (by omega) (by omega) hℱ_unif hℱ

end MainTheorem

/-! ### 5. Concrete `[Nontrivial]` Intended-Domain Joint Witnesses over `ZMod 2` -/

section MainWitnesses

/-- Joint `[Nontrivial]` even-rank attainment and strict-inequality witness over
$\mathbb{Z}/2\mathbb{Z}$ on $V_4 = (\mathbb{Z}/2\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})^2$
($k = 2, t = 1, n = 4$): the plane star `containingSubspaces E 2` around a line $E$ is a
$2$-uniform cover-free family of maximum size $7 = \binom{3}{1}_2 / \binom{1}{1}_2$, whereas the
Desarguesian $1$-spread on the same $4$-space is a $2$-uniform cover-free family (and
$S_2(1, 2, 4)$) of strictly smaller size $5 < 7$. -/
theorem exists_even_attainment_and_strict_lt_four_zmod_two :
    Nontrivial ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ∧
    ∃ (E : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))
      (ℱ_max ℱ_sub : Finset (Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))),
      E ∈ grassmannian (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) 1 ∧
      ℱ_max = containingSubspaces E 2 ∧
      ℱ_max ⊆ grassmannian (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) (2 * 1) ∧
      IsSubspaceCoverFree ℱ_max ∧ ℱ_max.card = 7 ∧
      (ℱ_max.card : ℝ) =
        (qBinom (Nat.card (ZMod 2))
          (Module.finrank (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) - 1) 1 : ℝ) /
        (qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 : ℝ) ∧
      IsQSteinerSystem 1 2 ℱ_sub ∧
      ℱ_sub ⊆ grassmannian (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) (2 * 1) ∧
      IsSubspaceCoverFree ℱ_sub ∧ ℱ_sub.card = 5 ∧
      (ℱ_sub.card : ℝ) <
        (qBinom (Nat.card (ZMod 2))
          (Module.finrank (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) - 1) 1 : ℝ) /
        (qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 : ℝ) := by
  classical
  let V₄ := (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hdim : Module.finrank (ZMod 2) V₄ = 4 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  obtain ⟨E, hEg⟩ := grassmannian_nonempty (F := ZMod 2) (V := V₄) (k := 1) (by omega)
  have hEdim : Module.finrank (ZMod 2) E = 1 := mem_grassmannian_iff.mp hEg
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWdim : Module.finrank (ZMod 2) W = 3 := by
    have hm := finrank_sup_add_finrank_inf_eq E W
    rw [hEW.sup_eq_top, hEW.inf_eq_bot, finrank_top (ZMod 2) V₄, finrank_bot, add_zero,
      hEdim, hdim] at hm
    omega
  have h𝒮 : IsQSteinerSystemOn 1 (2 * 1 - 1) W (grassmannianLe W 1) :=
    isQSteinerSystemOn_grassmannianLe_self le_rfl (by omega)
  obtain ⟨hmax_unif, hmax_cf, hmax_card⟩ := h𝒮.isSubspaceCoverFree_image_sup hEW.disjoint hEdim
  let ℱ_max := (grassmannianLe W 1).image (fun S ↦ E ⊔ S)
  have hmax_card7 : ℱ_max.card = 7 := by
    change ((grassmannianLe W 1).image (fun S ↦ E ⊔ S)).card = 7
    rw [hmax_card, hq, hWdim]
    decide
  have hcont_card7 : (containingSubspaces E 2).card = 7 := by
    rw [card_containingSubspaces (by omega), hq, hdim, hEdim]
    decide
  have hmax_eq_cont : ℱ_max = containingSubspaces E 2 := by
    refine Finset.eq_of_subset_of_card_le (fun F₀ hF₀ ↦ ?_) (by omega)
    have hdim2 : Module.finrank (ZMod 2) F₀ = 2 := mem_grassmannian_iff.mp (hmax_unif hF₀)
    rcases Finset.mem_image.mp hF₀ with ⟨S, -, rfl⟩
    exact mem_containingSubspaces_iff.mpr ⟨le_sup_left, hdim2⟩
  have hbound_val :
      (qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V₄ - 1) 1 : ℝ) /
        (qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 : ℝ) = 7 := by
    rw [hq, hdim, ← qBinom_natCast, ← qBinom_natCast]
    have h31 : qBinom 2 3 1 = 7 := by decide
    have h11 : qBinom 2 1 1 = 1 := by decide
    change ((qBinom 2 3 1 : ℕ) : ℝ) / ((qBinom 2 1 1 : ℕ) : ℝ) = 7
    rw [h31, h11]
    norm_num
  obtain ⟨ℱ_sub, hsub_steiner, hsub_card5⟩ := exists_isQSteinerSystem_one_two_four_zmod_two
  have hsub_unif : ℱ_sub ⊆ grassmannian (ZMod 2) V₄ (2 * 1) :=
    (isQSteinerSystem_iff.mp hsub_steiner).2.2.2.1
  have hsub_cf : IsSubspaceCoverFree ℱ_sub := by
    rw [isSubspaceCoverFree_iff]
    intro F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 _ hle
    have hbot : F₀ ⊓ F₁ = ⊥ := finrank_eq_zero.mp
      (Nat.lt_one_iff.mp (hsub_steiner.finrank_inf_lt_of_ne h₀ h₁ h01))
    rw [hbot, bot_sup_eq, le_inf_iff] at hle
    exact h02 (eq_of_le_of_finrank_eq hle.2
      ((mem_grassmannian_iff.mp (hsub_unif h₀)).trans
        (mem_grassmannian_iff.mp (hsub_unif h₂)).symm))
  refine ⟨inferInstance, E, ℱ_max, ℱ_sub, hEg, hmax_eq_cont, hmax_unif, hmax_cf, hmax_card7,
    ?_, hsub_steiner, hsub_unif, hsub_cf, hsub_card5, ?_⟩
  · rw [hbound_val, hmax_card7]; norm_num
  · rw [hbound_val, hsub_card5]; norm_num

/-- `[Nontrivial]` odd-rank attainment witness over $\mathbb{Z}/2\mathbb{Z}$ on
$V_3 = (\mathbb{Z}/2\mathbb{Z})^3$ ($k = 1, t = 1, n = 3$): the full line Grassmannian
`grassmannian (ZMod 2) (Fin 3 → ZMod 2) 1` is a $1$-uniform cover-free family and an ambient
$S_2(1, 1, 3)$ attaining the maximum size $7 = \binom{3}{1}_2 / \binom{1}{1}_2$. -/
theorem exists_odd_attainment_fin_three_zmod_two :
    Nontrivial (Fin 3 → ZMod 2) ∧
    let ℱ := grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1 - 1)
    ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1 - 1) ∧
    IsSubspaceCoverFree ℱ ∧
    IsQSteinerSystem 1 (2 * 1 - 1) ℱ ∧
    ℱ.card = 7 ∧
    (ℱ.card : ℝ) =
      (qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2)) 1 : ℝ) /
        (qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 : ℝ) := by
  have hdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have h𝒮 : IsQSteinerSystem 1 (2 * 1 - 1)
      (grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1 - 1)) :=
    isQSteinerSystem_grassmannian_self le_rfl (by omega)
  have hcf : IsSubspaceCoverFree (grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1 - 1)) :=
    h𝒮.isSubspaceCoverFree
  have hcard7 : (grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1 - 1)).card = 7 := by
    rw [card_grassmannian, Nat.card_zmod 2, hdim]
    decide
  exact ⟨inferInstance, Finset.Subset.refl _, hcf, h𝒮, hcard7,
    (card_cast_real_eq_div_iff_isQSteinerSystem le_rfl (by omega)
      (Finset.Subset.refl _) hcf).mpr h𝒮⟩

/-- Higher-rank $t = 2$ `[Nontrivial]` witness and structural non-attainment over
$\mathbb{Z}/2\mathbb{Z}$ on $V_5 = (\mathbb{Z}/2\mathbb{Z})^5$ ($k = 4, t = 2, n = 5$): two
coordinate hyperplanes form a $2$-element $4$-uniform cover-free family, the Gaussian binomial
divisibility $\binom{3}{2}_2 = 7 \mid 35 = \binom{4}{2}_2$ holds with quotient $5$, yet *every*
$4$-uniform cover-free family `ℱ ⊆ grassmannian (ZMod 2) (Fin 5 → ZMod 2) 4` satisfies
`ℱ.card < 5` because two distinct $3$-subspaces of a $4$-subspace $W$ must intersect in dimension
at least $2$. -/
theorem exists_four_uniform_and_card_lt_five_fin_five_zmod_two :
    Nontrivial (Fin 5 → ZMod 2) ∧
    qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 ∣
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 ∧
    qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 /
      qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 = 5 ∧
    (∃ ℱ₀ : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      ℱ₀ ⊆ grassmannian (ZMod 2) (Fin 5 → ZMod 2) (2 * 2) ∧
      IsSubspaceCoverFree ℱ₀ ∧ ℱ₀.card = 2) ∧
    (∀ ℱ : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 5 → ZMod 2) (2 * 2) →
      IsSubspaceCoverFree ℱ →
      ℱ.card < 5 ∧
        (ℱ.card : ℝ) <
          (qBinom (Nat.card (ZMod 2))
            (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 : ℝ) /
          (qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 : ℝ)) := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hdim : Module.finrank (ZMod 2) (Fin 5 → ZMod 2) = 5 := Module.finrank_fin_fun (ZMod 2)
  have hqb32 : qBinom 2 3 2 = 7 := by decide
  have hqb42 : qBinom 2 4 2 = 35 := by decide
  have hdvd : qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 ∣
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 := by
    rw [hq, hdim]; decide
  have hdiv5 : qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 /
      qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 = 5 := by
    rw [hq, hdim]; decide
  let K : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) := fun i ↦ LinearMap.ker (LinearMap.proj i)
  have hKdim : ∀ i : Fin 5, Module.finrank (ZMod 2) (K i) = 4 := fun i ↦ by
    have hsurj : Function.Surjective
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 5 ↦ ZMod 2) i) := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 5 ↦ ZMod 2) i)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top (ZMod 2) (ZMod 2), Module.finrank_self,
      hdim] at hrn
    change Module.finrank (ZMod 2) ↥(LinearMap.ker (LinearMap.proj i)) = 4
    omega
  have hK01 : K 0 ≠ K 1 := fun hEq ↦ by
    let v : Fin 5 → ZMod 2 := fun j ↦ if j = 1 then 1 else 0
    have hv0 : v ∈ K 0 := by change v 0 = 0; decide
    have hv1 : v ∈ K 1 := hEq ▸ hv0
    have hv1' : v 1 = 0 := hv1
    revert hv1'; decide
  let ℱ₀ : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {K 0, K 1}
  have hℱ₀_unif : ℱ₀ ⊆ grassmannian (ZMod 2) (Fin 5 → ZMod 2) (2 * 2) := by
    intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG1
    · exact mem_grassmannian_iff.mpr (hKdim 0)
    · rw [Finset.mem_singleton.mp hG1]
      exact mem_grassmannian_iff.mpr (hKdim 1)
  have hℱ₀_card : ℱ₀.card = 2 := Finset.card_pair hK01
  have hℱ₀_cf : IsSubspaceCoverFree ℱ₀ := isSubspaceCoverFree_of_card_le_two hℱ₀_card.le
  refine ⟨inferInstance, hdvd, hdiv5, ⟨ℱ₀, hℱ₀_unif, hℱ₀_cf, hℱ₀_card⟩, fun ℱ hℱ_unif hℱ ↦ ?_⟩
  have hmul_le := card_mul_qBinom_le_of_even_isSubspaceCoverFree
    (t := 2) (by decide) (by omega) hℱ_unif hℱ
  have hle5 : ℱ.card ≤ 5 := by
    rw [hq, hdim] at hmul_le
    change ℱ.card * qBinom 2 3 2 ≤ qBinom 2 4 2 at hmul_le
    rw [hqb32, hqb42] at hmul_le
    omega
  have hne5 : ℱ.card ≠ 5 := fun hcard5 ↦ by
    have hEq : ℱ.card * qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 1) 2 := by
      rw [hcard5, hq, hdim]
      decide
    obtain ⟨_, _, W, hWg, 𝒮, _, h𝒮, -⟩ :=
      (card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn
        (t := 2) (by decide) (by omega) hℱ_unif hℱ).mp hEq
    have hWdim : Module.finrank (ZMod 2) W = 4 := by
      have h := mem_grassmannian_iff.mp hWg
      omega
    have h𝒮_mul := h𝒮.card_mul_qBinom_eq
    rw [hq, hWdim] at h𝒮_mul
    change 𝒮.card * qBinom 2 3 2 = qBinom 2 4 2 at h𝒮_mul
    rw [hqb32, hqb42] at h𝒮_mul
    obtain ⟨S₁, hS₁, S₂, hS₂, hSne⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒮.card)
    have hinf_lt : Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) < 2 :=
      h𝒮.finrank_inf_lt_of_ne hS₁ hS₂ hSne
    have h𝒮_sub := (isQSteinerSystemOn_iff.mp h𝒮).2.2.2.1
    rcases mem_grassmannianLe_iff.mp (h𝒮_sub hS₁) with ⟨hS₁W, hS₁dim⟩
    rcases mem_grassmannianLe_iff.mp (h𝒮_sub hS₂) with ⟨hS₂W, hS₂dim⟩
    have hsup_le : Module.finrank (ZMod 2) ↥(S₁ ⊔ S₂) ≤ 4 :=
      hWdim ▸ finrank_mono (sup_le hS₁W hS₂W)
    have hm := finrank_sup_add_finrank_inf_eq S₁ S₂
    omega
  have hlt5 : ℱ.card < 5 := by omega
  refine ⟨hlt5, ?_⟩
  rw [hq, hdim, ← qBinom_natCast, ← qBinom_natCast]
  change (ℱ.card : ℝ) < ((qBinom 2 4 2 : ℕ) : ℝ) / ((qBinom 2 3 2 : ℕ) : ℝ)
  rw [hqb42, hqb32]
  have hlt5_real : (ℱ.card : ℝ) < 5 := by exact_mod_cast hlt5
  linarith

end MainWitnesses

end SubspacePart

end Papers.arxiv_2407_20614
