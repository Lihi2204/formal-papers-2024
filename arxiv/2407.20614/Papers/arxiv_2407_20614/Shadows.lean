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

public import PaperLib.LinearAlgebra.FiniteDimensional.Hsieh
public import Papers.arxiv_2407_20614.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.ComplementBijection

/-!
# Subspace Shadows, Complementary Projections, Private Subspaces, and Section 2 Errata

This module develops the subspace shadow operators, complementary projection fiber decompositions,
complement bijections, private and non-private subspace partitions, and compiling counterexamples
for the Section 2 errata of *On cover-free families of finite vector spaces* (`arXiv:2407.20614`):

- **Subspace lower and upper shadows**: `subspaceLowerShadowOn`,
  `subspaceLowerShadow`, `subspaceUpperShadowOn`, and
  `subspaceUpperShadow`, together with monotonicity, union/biUnion distributivity,
  rank-$1$ collapse to `{⊥}`, and the shadow-adjunction inclusion
  `subspaceLowerShadowOn W (r + 1) (subspaceUpperShadowOn W r ℋ) ⊆ ℋ`.
- **Complementary projections, disjoint-subspace families, and complement bijections**:
  `projAlong`, `disjointSubspaces`, fiber partition and cardinality formulas,
  fiber lower-shadow identity, and rank-complement bijections on finite Grassmannians.
- **Private and non-private subspaces for cover-free families**: `IsPrivateSubspace`,
  `privateSubspaces`, and `nonPrivateSubspaces`, complementary-sum private
  dichotomy, intersecting property of non-private $t$-subspaces, and Hsieh-derived bounds on
  $|N_t(F_0)|$ and $|M_t(F_0)|$.
- **Concrete witnesses and compiling counterexamples for Section 2 errata**: concrete witnesses on
  $(\mathbb{Z}/2\mathbb{Z})^3$ for private/non-private subspaces and machine-checked
  counterexamples over $\mathbb{F}_2$ certifying the two source discrepancies documented below.

## Main declarations

- `subspaceLowerShadowOn`, `subspaceLowerShadow`,
  `subspaceUpperShadowOn`, `subspaceUpperShadow`,
  `subspaceLowerShadowOn_subset_of_subspaceUpperShadowOn`,
  `subspaceLowerShadow_subset_of_subspaceUpperShadow`: relative and ambient subspace
  lower and upper shadows and their adjunction inclusion.
- `projAlong`, `disjointSubspaces`, `disjointSubspaces_sup_eq`,
  `projAlong_eq_iff_mem_disjointSubspaces`, `disjoint_disjointSubspaces_of_ne`,
  `disjointSubspaces_eq_biUnion`, `card_disjointSubspaces`,
  `subspaceLowerShadow_disjointSubspaces_sup`: complementary projections and
  disjoint-subspace fiber decompositions.
- `exists_bijective_isCompl_grassmannianLe`,
  `exists_bijective_isCompl_grassmannian`: complement bijections on finite Grassmannians.
- `IsPrivateSubspace`, `privateSubspaces`, `nonPrivateSubspaces`,
  `card_containingSubfamily_eq_one_or_of_subset_grassmannian`,
  `isIntersectingFamily_nonPrivateSubspaces`, `card_nonPrivateSubspaces_le`,
  `pow_mul_qBinom_le_card_privateSubspaces`: private/non-private subspace partitions and
  sharp bounds.
- `exists_isSubspaceCoverFree_fin_three_zmod_two`,
  `ekr_middle_minus_one_equality_counterexample_zmod_two`,
  `disjointShadow_empty_counterexample_zmod_two`,
  `disjointShadow_rank_one_equality_counterexample_zmod_two`: concrete witnesses and
  compiling errata counterexamples over $\mathbb{Z}/2\mathbb{Z}$.

## Source correspondence

- `main.tex`:
  - Section 2 (`lines 221–412`): subspace lower shadow $\Delta\mathcal{H}$ (`lines 222–225`,
    `subspaceLowerShadow`, `subspaceLowerShadowOn`,
    `subspaceLowerShadowOn_eq_subspaceLowerShadow_of_le`,
    `subspaceLowerShadowOn_mono`, `subspaceLowerShadow_mono`,
    `subspaceLowerShadowOn_union`, `subspaceLowerShadow_union`,
    `subspaceLowerShadowOn_biUnion`, `subspaceLowerShadow_biUnion`,
    `subspaceLowerShadow_one_of_nonempty`) and co-shadow / upper shadow $\chi\mathcal{H}$
    (`line 251`, `subspaceUpperShadow`, `subspaceUpperShadowOn`,
    `subspaceUpperShadowOn_mono`, `subspaceUpperShadow_mono`,
    `subspaceLowerShadowOn_subset_of_subspaceUpperShadowOn`,
    `subspaceLowerShadow_subset_of_subspaceUpperShadow`).
  - Theorem 2.1 (`\label{EKR}`, `lines 228–244`): Hsieh's $q$-Erdős–Ko–Rado theorem is imported
    from `PaperLib.LinearAlgebra.FiniteDimensional.Hsieh`
    (`Submodule.natCard_le_qBinom_pred_of_isIntersectingFamily`,
    `Submodule.natCard_eq_qBinom_pred_iff_exists_starSubspaceSet`).
  - Theorem 2.2 (`\label{k+1}`, `lines 250–256`): imported in parallel via the $q$-Lovász shadow
    layer.
  - Lemma 2.3 (`\label{lem}`, `lines 261–267`): `exists_bijective_isCompl_grassmannianLe`
    and `exists_bijective_isCompl_grassmannian` (bridged from
    `Submodule.exists_equiv_le_finrank_compl` and `Submodule.exists_equiv_finrank_compl`).
  - Lemma 2.4 (`\label{lemc21}`, `lines 271–272`): `card_disjointSubspaces`,
    `card_disjointSubspaces_top`, and `card_disjointSubspaces_sup`
    (`lines 275–279`, `296–299`, `\eqref{eq200}`).
  - Disjoint-subspace family $\left[U \atop k, 0\right]_M$ (`lines 275–279`) and complementary
    projection $\varphi_s$ (`lines 345–353`, `\eqref{e003}`): `projAlong`,
    `projAlong_le`, `projAlong_sup_eq`, `projAlong_eq_self_of_le`,
    `finrank_projAlong_eq`, `disjointSubspaces`,
    `disjointSubspaces_subset_grassmannianLe`, and
    `projAlong_mem_grassmannianLe`.
  - Lemma 2.5 (`\label{ca1}`, `lines 284–323`):
    `sup_eq_sup_of_mem_disjointSubspaces`,
    `projAlong_eq_iff_mem_disjointSubspaces`, `disjoint_disjointSubspaces_of_ne`
    (part (i)), and `disjointSubspaces_eq_biUnion` (part (ii)).
  - Remark 2.6 (`\label{r100}`, `lines 326–328`): `disjointSubspaces_sup_eq`.
  - Lemma 2.7 (`\label{l900}`, `lines 336–412`, specifically `line 411`):
    `subspaceLowerShadow_disjointSubspaces_sup`.
  - Section 3, Lemma 3.1 (`\label{r1}`, `lines 446–453`, with notation on `lines 435–438`):
    `IsPrivateSubspace`,
    `isPrivateSubspace_iff_containingSubfamily_eq_singleton`,
    `IsPrivateSubspace.mono_of_le`,
    `card_containingSubfamily_eq_one_or_of_sup_eq`,
    `card_containingSubfamily_eq_one_or_of_subset_grassmannian`, and
    `isPrivateSubspace_or_of_sup_eq`.
  - Section 3, Lemma 3.2 (`\label{s}`, `lines 460–480`): `privateSubspaces`,
    `nonPrivateSubspaces`, `disjoint_privateSubspaces_nonPrivateSubspaces`,
    `privateSubspaces_union_nonPrivateSubspaces`,
    `card_privateSubspaces_add_card_nonPrivateSubspaces`,
    `isIntersectingFamily_nonPrivateSubspaces`, `card_nonPrivateSubspaces_le`,
    `pow_mul_qBinom_le_card_privateSubspaces`, and
    `card_privateSubspaces_eq_iff_card_nonPrivateSubspaces_eq`.

## Formalization Notes

1. **Theorem 2.1 (`\label{EKR}`, `main.tex` lines 228–244) — equality condition omits the case
   $n = 2k - 1$**:
   `main.tex` states that for $k \ge 1$ and an intersecting family
   $\mathcal{H} \subseteq \left[V \atop k\right]$, $|\mathcal{H}| \le \binom{2k - 1}{k}_q$ if
   $2k - 1 \le n \le 2k$, and asserts that *"equality holds if and only if either (i) $n > 2k$ and
   $\bigcap_{H \in \mathcal{H}} H$ is a $1$-dimensional subspace, or (ii) $n = 2k$, and either
   $\bigcap_{H \in \mathcal{H}} H$ is a $1$-dimensional subspace or $\mathcal{H} = \left[W \atop
   k\right]$ for some $(2k - 1)$-dimensional subspace $W$ of $V$"*. When $n = 2k - 1$ (for example
   $q = 2, k = 2, n = 3$), the full Grassmannian $\mathcal{H} = \left[V \atop k\right]$ is
   intersecting (by dimension sum $k + k - (2k - 1) = 1 > 0$) and has cardinality
   $\binom{2k - 1}{k}_q$, attaining equality while neither (i) $n > 2k$ nor (ii) $n = 2k$ holds
   (and $\bigcap_{H \in \mathcal{H}} H = \{0\}$). Note also that at $n = 2k$, $\binom{n - 1}{k -
   1}_q = \binom{2k - 1}{k - 1}_q = \binom{2k - 1}{k}_q$, whereas at $n = 2k - 1$ ($k \ge 2$),
   $\binom{n - 1}{k - 1}_q = \binom{2k - 2}{k - 1}_q < \binom{2k - 1}{k}_q$. Certified by
   `ekr_middle_minus_one_equality_counterexample_zmod_two`. Downstream Lemma 3.2 in
   Section 3 applies Theorem 2.1 exclusively at $n = 2t, k = t$ (`F₀` of dimension $2t$), where
   clauses (i)–(ii) are completely unaffected.

2. **Lemma 2.7 (`\label{l900}`, `main.tex` lines 336–343) — two omitted hypotheses**:
   - **(a) Omitted hypothesis $k \le m$ (equivalently $\mathcal{H} \ne \emptyset$ when $m < k$)**:
     `main.tex` states Lemma 2.7 for any real number $m \in \mathbb{R}$ with $|\mathcal{H}| = q^k
     \binom{m}{k}_q$. When $m = k - 1$ (e.g. $q = 2, n = 3, k = 2, m = 1 \in \mathbb{Z}^+$),
     $\binom{k - 1}{k}_q = 0$ forces $\mathcal{H} = \emptyset$, which vacuously satisfies the fiber
     hypothesis $\left[A \oplus E \atop k, 0\right]_E \subseteq \mathcal{H}$ for all $A \in
     \mathcal{H}$ and has $|\Delta\mathcal{H}| = 0$, whereas the stated lower bound is
     $q^{k - 1} \binom{k - 1}{k - 1}_q = q^{k - 1} \ge 1 > 0$. Certified by
     `disjointShadow_empty_counterexample_zmod_two`.
   - **(b) Omitted hypothesis $k \ge 2$ in the equality characterization**:
     At $k = 1$, for **every** nonempty fiber-closed family $\mathcal{H} \subseteq \left[V \atop 1,
     0\right]_E$ we have $\Delta\mathcal{H} = \{\{0\}\}$, so $|\Delta\mathcal{H}| = 1 = q^0
     \binom{m}{0}_q$ holds **identically** for all $m \ge 1$ regardless of whether $m \in
     \mathbb{Z}^+$. In particular, for $q = 2, n = 3, k = 1$, taking the union of **two** fibers
     $\left[B_1 \oplus E \atop 1, 0\right]_E \cup \left[B_2 \oplus E \atop 1, 0\right]_E$ gives
     $|\mathcal{H}| = 4 = 2^1 \binom{m}{1}_2$ with $m = \log_2 3 \notin \mathbb{Z}^+$ ($1 < m < 2$)
     and $|\Delta\mathcal{H}| = 1 = 2^0 \binom{m}{0}_2$, refuting both $m \in \mathbb{Z}^+$ and the
     subspace representation $\mathcal{H} = \bigcup_{B \in \left[M \atop 1\right]} \left[B \oplus E
     \atop 1, 0\right]_E$ (whose size for $M \le W$ can only be $0, 2$, or $6$). Certified by
     `disjointShadow_rank_one_equality_counterexample_zmod_two`. Downstream, the proof of
     Theorem 1.2(i) equality (`main.tex` lines 1192–1215) applies Lemma 2.7 exclusively at
     $k = t \ge 2$ with $t \le m_E \le n - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule Real

/-! ### 1. Lower and Upper Subspace Shadows -/

section SubspaceShadows

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Relative subspace lower shadow inside $W$ at uniform rank $k$: for $k \ge 1$, the family of all
$(k - 1)$-dimensional subspaces $G \le W$ contained in at least one $H \in \mathcal{H}$ (and `∅`
when $k = 0$). -/
noncomputable def subspaceLowerShadowOn (W : Submodule F V) (k : ℕ)
    (ℋ : Finset (Submodule F V)) : Finset (Submodule F V) :=
  if 1 ≤ k then
    ((grassmannianLe W (k - 1)).finite_toSet.sep (fun G ↦ ∃ H ∈ ℋ, G ≤ H)).toFinset
  else ∅

/-- Definitional unfolding of `subspaceLowerShadowOn`. -/
theorem subspaceLowerShadowOn_def (W : Submodule F V) (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadowOn W k ℋ =
      if 1 ≤ k then
        ((grassmannianLe W (k - 1)).finite_toSet.sep (fun G ↦ ∃ H ∈ ℋ, G ≤ H)).toFinset
      else ∅ := rfl

/-- Membership characterization of `subspaceLowerShadowOn W k ℋ`. -/
@[simp, grind =] theorem mem_subspaceLowerShadowOn_iff {W G : Submodule F V} {k : ℕ}
    {ℋ : Finset (Submodule F V)} :
    G ∈ subspaceLowerShadowOn W k ℋ ↔
      1 ≤ k ∧ G ≤ W ∧ Module.finrank F G = k - 1 ∧ ∃ H ∈ ℋ, G ≤ H := by
  rw [subspaceLowerShadowOn_def]
  split_ifs with hk
  · simp [hk, and_assoc]
  · simp [hk]

/-- At $k = 0$, `subspaceLowerShadowOn W 0 ℋ = ∅`. -/
@[simp, grind =] theorem subspaceLowerShadowOn_zero (W : Submodule F V)
    (ℋ : Finset (Submodule F V)) : subspaceLowerShadowOn W 0 ℋ = ∅ := rfl

/-- The relative lower shadow of the empty family is empty. -/
@[simp, grind =] theorem subspaceLowerShadowOn_empty (W : Submodule F V) (k : ℕ) :
    subspaceLowerShadowOn W k ∅ = ∅ := by ext G; simp

/-- Ambient subspace lower shadow in $V$ at uniform rank $k$: for $k \ge 1$, the family of all
$(k - 1)$-dimensional subspaces of $V$ contained in at least one $H \in \mathcal{H}$ (and `∅` when
$k = 0$). -/
noncomputable def subspaceLowerShadow (k : ℕ) (ℋ : Finset (Submodule F V)) :
    Finset (Submodule F V) :=
  if 1 ≤ k then
    ((grassmannian F V (k - 1)).finite_toSet.sep (fun G ↦ ∃ H ∈ ℋ, G ≤ H)).toFinset
  else ∅

/-- Definitional unfolding of `subspaceLowerShadow`. -/
theorem subspaceLowerShadow_def (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadow k ℋ =
      if 1 ≤ k then
        ((grassmannian F V (k - 1)).finite_toSet.sep (fun G ↦ ∃ H ∈ ℋ, G ≤ H)).toFinset
      else ∅ := rfl

/-- Membership characterization of `subspaceLowerShadow k ℋ`. -/
@[simp, grind =] theorem mem_subspaceLowerShadow_iff {G : Submodule F V} {k : ℕ}
    {ℋ : Finset (Submodule F V)} :
    G ∈ subspaceLowerShadow k ℋ ↔
      1 ≤ k ∧ Module.finrank F G = k - 1 ∧ ∃ H ∈ ℋ, G ≤ H := by
  rw [subspaceLowerShadow_def]
  split_ifs with hk
  · simp [hk]
  · simp [hk]

/-- At $k = 0$, `subspaceLowerShadow 0 ℋ = ∅`. -/
@[simp, grind =] theorem subspaceLowerShadow_zero (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadow 0 ℋ = ∅ := rfl

/-- The ambient lower shadow of the empty family is empty. -/
@[simp, grind =] theorem subspaceLowerShadow_empty (k : ℕ) :
    subspaceLowerShadow k (∅ : Finset (Submodule F V)) = ∅ := by ext G; simp

/-- On `⊤ : Submodule F V`, `subspaceLowerShadowOn` coincides with `subspaceLowerShadow`. -/
@[simp, grind =] theorem subspaceLowerShadowOn_top (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadowOn (⊤ : Submodule F V) k ℋ = subspaceLowerShadow k ℋ := by ext G; simp

/-- When every $H \in \mathcal{H}$ satisfies $H \le W$, `subspaceLowerShadowOn W k ℋ` equals
`subspaceLowerShadow k ℋ`. -/
theorem subspaceLowerShadowOn_eq_subspaceLowerShadow_of_le {W : Submodule F V} {k : ℕ}
    {ℋ : Finset (Submodule F V)} (hℋW : ∀ H ∈ ℋ, H ≤ W) :
    subspaceLowerShadowOn W k ℋ = subspaceLowerShadow k ℋ := by
  ext G
  simp only [mem_subspaceLowerShadowOn_iff, mem_subspaceLowerShadow_iff]
  exact ⟨fun ⟨hk, _, hdim, hH⟩ ↦ ⟨hk, hdim, hH⟩,
    fun ⟨hk, hdim, H, hH, hGH⟩ ↦ ⟨hk, hGH.trans (hℋW H hH), hdim, H, hH, hGH⟩⟩

/-- Monotonicity of `subspaceLowerShadowOn`. -/
theorem subspaceLowerShadowOn_mono {W : Submodule F V} {k : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)}
    (hsub : ℋ₁ ⊆ ℋ₂) : subspaceLowerShadowOn W k ℋ₁ ⊆ subspaceLowerShadowOn W k ℋ₂ := by
  intro G hG
  rcases mem_subspaceLowerShadowOn_iff.mp hG with ⟨hk, hGW, hdim, H, hH, hGH⟩
  exact mem_subspaceLowerShadowOn_iff.mpr ⟨hk, hGW, hdim, H, hsub hH, hGH⟩

/-- Monotonicity of `subspaceLowerShadow`. -/
theorem subspaceLowerShadow_mono {k : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)} (hsub : ℋ₁ ⊆ ℋ₂) :
    subspaceLowerShadow k ℋ₁ ⊆ subspaceLowerShadow k ℋ₂ := by
  rw [← subspaceLowerShadowOn_top, ← subspaceLowerShadowOn_top]
  exact subspaceLowerShadowOn_mono hsub

/-- `subspaceLowerShadowOn` distributes over finite unions. -/
theorem subspaceLowerShadowOn_union [DecidableEq (Submodule F V)] (W : Submodule F V) (k : ℕ)
    (ℋ₁ ℋ₂ : Finset (Submodule F V)) :
    subspaceLowerShadowOn W k (ℋ₁ ∪ ℋ₂) =
      subspaceLowerShadowOn W k ℋ₁ ∪ subspaceLowerShadowOn W k ℋ₂ := by
  ext G; simp only [mem_subspaceLowerShadowOn_iff, Finset.mem_union]; aesop

/-- `subspaceLowerShadow` distributes over finite unions. -/
theorem subspaceLowerShadow_union [DecidableEq (Submodule F V)] (k : ℕ)
    (ℋ₁ ℋ₂ : Finset (Submodule F V)) :
    subspaceLowerShadow k (ℋ₁ ∪ ℋ₂) =
      subspaceLowerShadow k ℋ₁ ∪ subspaceLowerShadow k ℋ₂ := by
  simp only [← subspaceLowerShadowOn_top, subspaceLowerShadowOn_union]

/-- `subspaceLowerShadowOn` distributes over `Finset.biUnion`. -/
theorem subspaceLowerShadowOn_biUnion [DecidableEq (Submodule F V)] {ι : Type*}
    (W : Submodule F V) (k : ℕ) (s : Finset ι) (f : ι → Finset (Submodule F V)) :
    subspaceLowerShadowOn W k (s.biUnion f) =
      s.biUnion (fun i ↦ subspaceLowerShadowOn W k (f i)) := by
  ext G; simp only [mem_subspaceLowerShadowOn_iff, Finset.mem_biUnion]; aesop

/-- `subspaceLowerShadow` distributes over `Finset.biUnion`. -/
theorem subspaceLowerShadow_biUnion [DecidableEq (Submodule F V)] {ι : Type*} (k : ℕ)
    (s : Finset ι) (f : ι → Finset (Submodule F V)) :
    subspaceLowerShadow k (s.biUnion f) = s.biUnion (fun i ↦ subspaceLowerShadow k (f i)) := by
  simp only [← subspaceLowerShadowOn_top, subspaceLowerShadowOn_biUnion]

/-- At rank $k = 1$, the lower shadow of any nonempty family $\mathcal{H}$ equals `{⊥}`. -/
theorem subspaceLowerShadow_one_of_nonempty {ℋ : Finset (Submodule F V)} (hℋ : ℋ.Nonempty) :
    subspaceLowerShadow 1 ℋ = {⊥} := by
  obtain ⟨H₀, hH₀⟩ := hℋ
  ext G
  simp only [mem_subspaceLowerShadow_iff, le_refl, Nat.sub_self, finrank_eq_zero, true_and,
    Finset.mem_singleton]
  exact ⟨And.left, fun hG ↦ ⟨hG, H₀, hH₀, hG ▸ bot_le⟩⟩

/-- Relative subspace upper shadow inside $W$ at uniform rank $r$: the family of all
$(r + 1)$-dimensional subspaces $U \le W$ whose entire $r$-dimensional Grassmannian lies in
$\mathcal{H}$. -/
noncomputable def subspaceUpperShadowOn (W : Submodule F V) (r : ℕ)
    (ℋ : Finset (Submodule F V)) : Finset (Submodule F V) :=
  ((grassmannianLe W (r + 1)).finite_toSet.sep
    (fun U ↦ grassmannianLe U r ⊆ ℋ)).toFinset

/-- Definitional unfolding of `subspaceUpperShadowOn`. -/
theorem subspaceUpperShadowOn_def (W : Submodule F V) (r : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceUpperShadowOn W r ℋ =
      ((grassmannianLe W (r + 1)).finite_toSet.sep
        (fun U ↦ grassmannianLe U r ⊆ ℋ)).toFinset := rfl

/-- Membership characterization of `subspaceUpperShadowOn W r ℋ`. -/
@[simp, grind =] theorem mem_subspaceUpperShadowOn_iff {W U : Submodule F V} {r : ℕ}
    {ℋ : Finset (Submodule F V)} :
    U ∈ subspaceUpperShadowOn W r ℋ ↔
      U ≤ W ∧ Module.finrank F U = r + 1 ∧ grassmannianLe U r ⊆ ℋ := by
  simp [subspaceUpperShadowOn_def, and_assoc]

/-- Ambient subspace upper shadow in $V$ at uniform rank $r$: the family of all
$(r + 1)$-dimensional subspaces $U \le V$ whose entire $r$-dimensional Grassmannian lies in
$\mathcal{H}$. -/
noncomputable def subspaceUpperShadow (r : ℕ) (ℋ : Finset (Submodule F V)) :
    Finset (Submodule F V) :=
  ((grassmannian F V (r + 1)).finite_toSet.sep
    (fun U ↦ grassmannianLe U r ⊆ ℋ)).toFinset

/-- Definitional unfolding of `subspaceUpperShadow`. -/
theorem subspaceUpperShadow_def (r : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceUpperShadow r ℋ =
      ((grassmannian F V (r + 1)).finite_toSet.sep
        (fun U ↦ grassmannianLe U r ⊆ ℋ)).toFinset := rfl

/-- Membership characterization of `subspaceUpperShadow r ℋ`. -/
@[simp, grind =] theorem mem_subspaceUpperShadow_iff {U : Submodule F V} {r : ℕ}
    {ℋ : Finset (Submodule F V)} :
    U ∈ subspaceUpperShadow r ℋ ↔
      Module.finrank F U = r + 1 ∧ grassmannianLe U r ⊆ ℋ := by
  simp [subspaceUpperShadow_def]

/-- On `⊤ : Submodule F V`, `subspaceUpperShadowOn` coincides with `subspaceUpperShadow`. -/
@[simp, grind =] theorem subspaceUpperShadowOn_top (r : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceUpperShadowOn (⊤ : Submodule F V) r ℋ = subspaceUpperShadow r ℋ := by ext U; simp

/-- Monotonicity of `subspaceUpperShadowOn`. -/
theorem subspaceUpperShadowOn_mono {W : Submodule F V} {r : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)}
    (hsub : ℋ₁ ⊆ ℋ₂) : subspaceUpperShadowOn W r ℋ₁ ⊆ subspaceUpperShadowOn W r ℋ₂ := by
  intro U hU
  rcases mem_subspaceUpperShadowOn_iff.mp hU with ⟨hUW, hdim, hUsub⟩
  exact mem_subspaceUpperShadowOn_iff.mpr ⟨hUW, hdim, hUsub.trans hsub⟩

/-- Monotonicity of `subspaceUpperShadow`. -/
theorem subspaceUpperShadow_mono {r : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)} (hsub : ℋ₁ ⊆ ℋ₂) :
    subspaceUpperShadow r ℋ₁ ⊆ subspaceUpperShadow r ℋ₂ := by
  rw [← subspaceUpperShadowOn_top, ← subspaceUpperShadowOn_top]
  exact subspaceUpperShadowOn_mono hsub

/-- Shadow-adjunction inclusion inside $W$: the lower shadow at rank $r + 1$ of the upper shadow at
rank $r$ of $\mathcal{H}$ is contained in $\mathcal{H}$. -/
theorem subspaceLowerShadowOn_subset_of_subspaceUpperShadowOn (W : Submodule F V) (r : ℕ)
    (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadowOn W (r + 1) (subspaceUpperShadowOn W r ℋ) ⊆ ℋ := by
  intro G hG
  rcases mem_subspaceLowerShadowOn_iff.mp hG with ⟨-, -, hGdim, U, hU, hGU⟩
  rw [Nat.add_sub_cancel] at hGdim
  exact (mem_subspaceUpperShadowOn_iff.mp hU).2.2 (mem_grassmannianLe_iff.mpr ⟨hGU, hGdim⟩)

/-- Ambient shadow-adjunction inclusion: $\Delta(\nabla\mathcal{H}) \subseteq \mathcal{H}$. -/
theorem subspaceLowerShadow_subset_of_subspaceUpperShadow (r : ℕ)
    (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadow (r + 1) (subspaceUpperShadow r ℋ) ⊆ ℋ := by
  simpa using subspaceLowerShadowOn_subset_of_subspaceUpperShadowOn (⊤ : Submodule F V) r ℋ

end SubspaceShadows

/-! ### 2. Complementary Projections, Disjoint-Subspace Families, and Complement Bijections -/

section ComplementaryProjectionRing

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Lattice projection of a submodule $A$ onto $W$ along $M$:
$\varphi_{M, W}(A) = (A \sqcup M) \sqcap W$. -/
def projAlong (M W A : Submodule R V) : Submodule R V := (A ⊔ M) ⊓ W

/-- Definitional unfolding of `projAlong`. -/
theorem projAlong_def (M W A : Submodule R V) : projAlong M W A = (A ⊔ M) ⊓ W := rfl

/-- Membership characterization of `projAlong M W A`. -/
@[simp, grind =] theorem mem_projAlong_iff {M W A : Submodule R V} {x : V} :
    x ∈ projAlong M W A ↔ x ∈ A ⊔ M ∧ x ∈ W := Iff.rfl

/-- `projAlong M W A` is always contained in $W$. -/
theorem projAlong_le (M W A : Submodule R V) : projAlong M W A ≤ W := inf_le_right

/-- Whenever $A \le W \sqcup M$, joining `projAlong M W A` with $M$ recovers $A \sqcup M$. -/
theorem projAlong_sup_eq {M W A : Submodule R V} (hA : A ≤ W ⊔ M) :
    projAlong M W A ⊔ M = A ⊔ M := by
  calc
    ((A ⊔ M) ⊓ W) ⊔ M = M ⊔ (W ⊓ (M ⊔ A)) := by rw [sup_comm, inf_comm, sup_comm A M]
    _ = (M ⊔ A) ⊓ (M ⊔ W) := (inf_sup_of_le le_sup_left).symm
    _ = A ⊔ M := by rw [sup_comm M A, sup_comm M W, inf_eq_left.mpr (sup_le hA le_sup_right)]

/-- If $M \sqcap W = \bot$ and $A \le W$, then `projAlong M W A = A`. -/
theorem projAlong_eq_self_of_le {M W A : Submodule R V}
    (hMW : Disjoint M W) (hAW : A ≤ W) : projAlong M W A = A := by
  rw [projAlong_def, sup_comm A M, inf_comm, inf_sup_of_disjoint_of_le hMW le_rfl hAW,
    inf_eq_right.mpr hAW]

end ComplementaryProjectionRing

section DisjointSubspacesAndBijection

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [Finite F] in
/-- When $M \sqcap W = \bot$, $A \le W \sqcup M$, and $M \sqcap A = \bot$, `projAlong M W A` has the
same dimension as $A$. -/
theorem finrank_projAlong_eq {M W A : Submodule F V}
    (hMW : Disjoint M W) (hA : A ≤ W ⊔ M) (hMA : Disjoint M A) :
    Module.finrank F ↥(projAlong M W A) = Module.finrank F A := by
  have hdisjB : Disjoint (projAlong M W A) M := hMW.symm.mono_left (projAlong_le M W A)
  have h1 := finrank_sup_add_finrank_inf_eq (projAlong M W A) M
  have h2 := finrank_sup_add_finrank_inf_eq A M
  rw [hdisjB.eq_bot, finrank_bot, add_zero, projAlong_sup_eq hA] at h1
  rw [hMA.symm.eq_bot, finrank_bot, add_zero] at h2
  omega

/-- The family $\left[U \atop k, 0\right]_M$ of $k$-dimensional subspaces $A \le U$ satisfying
$M \sqcap A = \bot$. -/
noncomputable def disjointSubspaces (U M : Submodule F V) (k : ℕ) : Finset (Submodule F V) :=
  ((grassmannianLe U k).finite_toSet.sep (fun A ↦ Disjoint M A)).toFinset

/-- Definitional unfolding of `disjointSubspaces`. -/
theorem disjointSubspaces_def (U M : Submodule F V) (k : ℕ) :
    disjointSubspaces U M k =
      ((grassmannianLe U k).finite_toSet.sep (fun A ↦ Disjoint M A)).toFinset := rfl

/-- Membership characterization of `disjointSubspaces U M k`. -/
@[simp, grind =] theorem mem_disjointSubspaces_iff {U M A : Submodule F V} {k : ℕ} :
    A ∈ disjointSubspaces U M k ↔ A ≤ U ∧ Disjoint M A ∧ Module.finrank F A = k := by
  simp only [disjointSubspaces_def, Set.Finite.mem_toFinset, Finset.mem_coe,
    mem_grassmannianLe_iff, Set.mem_ofPred_eq]
  tauto

/-- Every member of `disjointSubspaces U M k` belongs to `grassmannianLe U k`. -/
theorem disjointSubspaces_subset_grassmannianLe (U M : Submodule F V) (k : ℕ) :
    disjointSubspaces U M k ⊆ grassmannianLe U k := fun _ hA ↦
  mem_grassmannianLe_iff.mpr ⟨(mem_disjointSubspaces_iff.mp hA).1,
    (mem_disjointSubspaces_iff.mp hA).2.2⟩

/-- At $k = 0$, `disjointSubspaces U M 0 = {⊥}`. -/
@[simp, grind =] theorem disjointSubspaces_zero (U M : Submodule F V) :
    disjointSubspaces U M 0 = {⊥} := by
  ext A; simp only [mem_disjointSubspaces_iff, finrank_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2.2, fun h ↦ by subst h; exact ⟨bot_le, disjoint_bot_right, rfl⟩⟩

/-- When $M = \bot$, `disjointSubspaces U ⊥ k` equals `grassmannianLe U k`. -/
@[simp, grind =] theorem disjointSubspaces_bot (U : Submodule F V) (k : ℕ) :
    disjointSubspaces U ⊥ k = grassmannianLe U k := by ext A; simp

/-- When $M \sqcap W = \bot$ and $k \le \dim_F W$, `projAlong M W` maps
`disjointSubspaces (W ⊔ M) M k` into `grassmannianLe W k`. -/
theorem projAlong_mem_grassmannianLe {M W A : Submodule F V} {k : ℕ}
    (hMW : Disjoint M W) (hA : A ∈ disjointSubspaces (W ⊔ M) M k) :
    projAlong M W A ∈ grassmannianLe W k := by
  rcases mem_disjointSubspaces_iff.mp hA with ⟨hAWM, hMA, hAdim⟩
  exact mem_grassmannianLe_iff.mpr ⟨projAlong_le M W A,
    (finrank_projAlong_eq hMW hAWM hMA).trans hAdim⟩

/-- If $M \sqcap B = \bot$, $\dim_F B = k$, and
$A \in \mathrm{disjointSubspaces}\ (B \sqcup M)\ M\ k$, then $A \sqcup M = B \sqcup M$. -/
theorem sup_eq_sup_of_mem_disjointSubspaces {M B A : Submodule F V} {k : ℕ}
    (hMB : Disjoint M B) (hBdim : Module.finrank F B = k)
    (hA : A ∈ disjointSubspaces (B ⊔ M) M k) : A ⊔ M = B ⊔ M := by
  rcases mem_disjointSubspaces_iff.mp hA with ⟨hABM, hMA, hAdim⟩
  refine eq_of_le_of_finrank_eq (sup_le hABM le_sup_right) ?_
  have h1 := finrank_sup_add_finrank_inf_eq A M
  have h2 := finrank_sup_add_finrank_inf_eq B M
  rw [hMA.symm.eq_bot, finrank_bot, add_zero, hAdim] at h1
  rw [hMB.symm.eq_bot, finrank_bot, add_zero, hBdim] at h2
  omega

/-- Fiber invariance: for $M \sqcap B = \bot$, $\dim_F B = k$, and
$A \in \mathrm{disjointSubspaces}\ (B \sqcup M)\ M\ k$,
`disjointSubspaces (A ⊔ M) M k = disjointSubspaces (B ⊔ M) M k`. -/
theorem disjointSubspaces_sup_eq {M B A : Submodule F V} {k : ℕ}
    (hMB : Disjoint M B) (hBdim : Module.finrank F B = k)
    (hA : A ∈ disjointSubspaces (B ⊔ M) M k) :
    disjointSubspaces (A ⊔ M) M k = disjointSubspaces (B ⊔ M) M k := by
  rw [sup_eq_sup_of_mem_disjointSubspaces hMB hBdim hA]

/-- Preimage characterization of `projAlong M W` on `disjointSubspaces (W ⊔ M) M k`: for
$M \sqcap W = \bot$, $B \in \mathrm{grassmannianLe}\ W\ k$, and
$A \in \mathrm{disjointSubspaces}\ (W \sqcup M)\ M\ k$, `projAlong M W A = B` holds iff
$A \in \mathrm{disjointSubspaces}\ (B \sqcup M)\ M\ k$. -/
theorem projAlong_eq_iff_mem_disjointSubspaces {M W B A : Submodule F V} {k : ℕ}
    (hMW : Disjoint M W) (hB : B ∈ grassmannianLe W k)
    (hA : A ∈ disjointSubspaces (W ⊔ M) M k) :
    projAlong M W A = B ↔ A ∈ disjointSubspaces (B ⊔ M) M k := by
  rcases mem_grassmannianLe_iff.mp hB with ⟨hBW, hBdim⟩
  rcases mem_disjointSubspaces_iff.mp hA with ⟨hAWM, hMA, hAdim⟩
  refine ⟨fun hEq ↦ ?_, fun hAB ↦ ?_⟩
  · refine mem_disjointSubspaces_iff.mpr ⟨?_, hMA, hAdim⟩
    calc A ≤ A ⊔ M := le_sup_left
      _ = projAlong M W A ⊔ M := (projAlong_sup_eq hAWM).symm
      _ = B ⊔ M := by rw [hEq]
  · have hEqSup := sup_eq_sup_of_mem_disjointSubspaces (hMW.mono_right hBW) hBdim hAB
    rw [projAlong_def, hEqSup]
    exact projAlong_eq_self_of_le hMW hBW

/-- Distinct $k$-subspaces $B_1 \ne B_2$ inside $W$ ($M \sqcap W = \bot$) have disjoint
disjoint-subspace fibers `disjointSubspaces (B₁ ⊔ M) M k` and `disjointSubspaces (B₂ ⊔ M) M k`. -/
theorem disjoint_disjointSubspaces_of_ne {M W B₁ B₂ : Submodule F V} {k : ℕ}
    (hMW : Disjoint M W) (hB₁ : B₁ ∈ grassmannianLe W k) (hB₂ : B₂ ∈ grassmannianLe W k)
    (hne : B₁ ≠ B₂) :
    Disjoint (disjointSubspaces (B₁ ⊔ M) M k) (disjointSubspaces (B₂ ⊔ M) M k) := by
  rw [Finset.disjoint_left]; intro A hA₁ hA₂
  have hAW : A ∈ disjointSubspaces (W ⊔ M) M k := by
    rcases mem_disjointSubspaces_iff.mp hA₁ with ⟨hAB₁, hMA, hAdim⟩
    exact mem_disjointSubspaces_iff.mpr
      ⟨hAB₁.trans (sup_le_sup_right (mem_grassmannianLe_iff.mp hB₁).1 M), hMA, hAdim⟩
  exact hne (((projAlong_eq_iff_mem_disjointSubspaces hMW hB₁ hAW).mpr hA₁).symm.trans
    ((projAlong_eq_iff_mem_disjointSubspaces hMW hB₂ hAW).mpr hA₂))

/-- Fiber partition of `disjointSubspaces (W ⊔ M) M k` over `B ∈ grassmannianLe W k` when
$M \sqcap W = \bot$. -/
theorem disjointSubspaces_eq_biUnion [DecidableEq (Submodule F V)] {M W : Submodule F V}
    (hMW : Disjoint M W) (k : ℕ) :
    disjointSubspaces (W ⊔ M) M k =
      (grassmannianLe W k).biUnion (fun B ↦ disjointSubspaces (B ⊔ M) M k) := by
  ext A; simp only [Finset.mem_biUnion]
  refine ⟨fun hA ↦ ⟨projAlong M W A, projAlong_mem_grassmannianLe hMW hA,
    (projAlong_eq_iff_mem_disjointSubspaces hMW
      (projAlong_mem_grassmannianLe hMW hA) hA).mp rfl⟩, ?_⟩
  rintro ⟨B, hB, hAB⟩
  rcases mem_disjointSubspaces_iff.mp hAB with ⟨hABM, hMA, hAdim⟩
  exact mem_disjointSubspaces_iff.mpr
    ⟨hABM.trans (sup_le_sup_right (mem_grassmannianLe_iff.mp hB).1 M), hMA, hAdim⟩

/-- Cardinality of `disjointSubspaces U M k` for $M \le U$:
$|\left[U \atop k, 0\right]_M| = |F|^{k \dim_F M} \binom{\dim_F U - \dim_F M}{k}_{|F|}$. -/
theorem card_disjointSubspaces {U M : Submodule F V} (hMU : M ≤ U) (k : ℕ) :
    (disjointSubspaces U M k).card =
      (Nat.card F) ^ (k * Module.finrank F M) *
        qBinom (Nat.card F) (Module.finrank F U - Module.finrank F M) k := by
  let S : Set (Submodule F U) :=
    {P : Submodule F U | Module.finrank F P = k ∧ P ⊓ M.comap U.subtype = ⊥}
  have hbij : (disjointSubspaces U M k).card = Nat.card S := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun A ↦ ⟨A.1.comap U.subtype, ?_⟩
        invFun := fun P ↦ ⟨P.1.map U.subtype, ?_⟩
        left_inv := fun A ↦ Subtype.ext (by
          dsimp only
          rw [map_comap_eq, range_subtype, inf_eq_right.mpr (mem_disjointSubspaces_iff.mp A.2).1])
        right_inv := fun P ↦ Subtype.ext (comap_map_eq_of_injective U.injective_subtype P.1) }
    · rcases mem_disjointSubspaces_iff.mp A.2 with ⟨hAU, hMA, hAdim⟩
      have hdimP : Module.finrank F ↥(A.1.comap U.subtype) = k := by
        have h := finrank_map_subtype_eq U (A.1.comap U.subtype)
        rw [map_comap_eq, range_subtype, inf_eq_right.mpr hAU, hAdim] at h
        exact h.symm
      have hbotP : A.1.comap U.subtype ⊓ M.comap U.subtype = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨x, hxU⟩ ⟨hxA, hxM⟩
        exact Subtype.ext (show x = 0 from hMA.symm.le_bot ⟨hxA, hxM⟩)
      exact ⟨hdimP, hbotP⟩
    · rcases P.2 with ⟨hPdim, hPbot⟩
      refine mem_disjointSubspaces_iff.mpr ⟨map_subtype_le U P.1, ?_,
        (finrank_map_subtype_eq U P.1).trans hPdim⟩
      rw [disjoint_iff_inf_le]
      have hmap : (M.comap U.subtype ⊓ P.1).map U.subtype = ⊥ := by
        rw [inf_comm, hPbot, Submodule.map_bot]
      rw [map_inf U.subtype U.injective_subtype, map_comap_eq, range_subtype,
        inf_eq_right.mpr hMU] at hmap
      exact hmap.le
  rw [hbij]
  have hMdim : Module.finrank F ↥(M.comap U.subtype) = Module.finrank F M := by
    have h := finrank_map_subtype_eq U (M.comap U.subtype)
    rw [map_comap_eq, range_subtype, inf_eq_right.mpr hMU] at h
    exact h.symm
  have hcount := natCard_finrank_eq_add_and_inf_eq (V := U) (M.comap U.subtype) ⊥ bot_le k
  rw [finrank_bot, zero_add, Nat.sub_zero, hMdim, mul_comm (Module.finrank F M) k,
    mul_comm (qBinom _ _ _)] at hcount
  rw [← hcount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- Ambient cardinality of `disjointSubspaces ⊤ M k`:
$|\left[V \atop k, 0\right]_M| = |F|^{k \dim_F M} \binom{\dim_F V - \dim_F M}{k}_{|F|}$. -/
theorem card_disjointSubspaces_top (M : Submodule F V) (k : ℕ) :
    (disjointSubspaces (⊤ : Submodule F V) M k).card =
      (Nat.card F) ^ (k * Module.finrank F M) *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F M) k := by
  simpa [finrank_top F V] using card_disjointSubspaces (le_top : M ≤ ⊤) k

/-- Fiber cardinality: when $M \sqcap B = \bot$ and $\dim_F B = k$,
`#(disjointSubspaces (B ⊔ M) M k) = (Nat.card F) ^ (k * Module.finrank F M)`. -/
theorem card_disjointSubspaces_sup {M B : Submodule F V} {k : ℕ}
    (hMB : Disjoint M B) (hBdim : Module.finrank F B = k) :
    (disjointSubspaces (B ⊔ M) M k).card = (Nat.card F) ^ (k * Module.finrank F M) := by
  rw [card_disjointSubspaces le_sup_right k]
  have hdim := finrank_sup_add_finrank_inf_eq B M
  rw [hMB.symm.eq_bot, finrank_bot, add_zero, hBdim] at hdim
  have hsub : Module.finrank F ↥(B ⊔ M) - Module.finrank F M = k := by omega
  rw [hsub, qBinom_self, mul_one]

/-- Relative rank-complement bijection inside $W$: for $k \le \dim_F W$, there exists a map
$\psi : \mathrm{Submodule}\ F\ V \to \mathrm{Submodule}\ F\ V$ mapping `grassmannianLe W k`
bijectively onto `grassmannianLe W (Module.finrank F W - k)` with $A \sqcap \psi(A) = \bot$ and
$A \sqcup \psi(A) = W$ for all $A \in \mathrm{grassmannianLe}\ W\ k$. -/
theorem exists_bijective_isCompl_grassmannianLe {W : Submodule F V} {k : ℕ}
    (hk : k ≤ Module.finrank F W) :
    ∃ ψ : Submodule F V → Submodule F V,
      Set.BijOn ψ (grassmannianLe W k) (grassmannianLe W (Module.finrank F W - k)) ∧
      ∀ A ∈ grassmannianLe W k, A ⊓ ψ A = ⊥ ∧ A ⊔ ψ A = W := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_le_finrank_compl W hk
  let ψ : Submodule F V → Submodule F V := fun A ↦
    if hA : A ≤ W ∧ Module.finrank F A = k then (e ⟨A, hA⟩).1 else ⊥
  refine ⟨ψ, ⟨fun A hA ↦ ?_, fun A₁ h₁ A₂ h₂ hEq ↦ ?_, fun B hB ↦ ?_⟩, fun A hA ↦ ?_⟩
  · have hA' := mem_grassmannianLe_iff.mp hA
    simpa [ψ, hA'] using mem_grassmannianLe_iff.mpr (e ⟨A, hA'⟩).2
  · have h₁' := mem_grassmannianLe_iff.mp h₁
    have h₂' := mem_grassmannianLe_iff.mp h₂
    simp only [ψ, h₁', h₂', and_self, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  · have hB' := mem_grassmannianLe_iff.mp hB
    let A := e.symm ⟨B, hB'⟩
    refine ⟨A.1, mem_grassmannianLe_iff.mpr A.2, ?_⟩
    simp only [ψ, A.2, and_self, ↓reduceDIte]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨B, hB'⟩)
  · have hA' := mem_grassmannianLe_iff.mp hA
    simpa [ψ, hA'] using he ⟨A, hA'⟩

/-- Ambient rank-complement bijection on $V$: for $k \le \dim_F V$, there exists a map
$\psi : \mathrm{Submodule}\ F\ V \to \mathrm{Submodule}\ F\ V$ mapping `grassmannian F V k`
bijectively onto `grassmannian F V (Module.finrank F V - k)` with `IsCompl A (ψ A)` for every
$A \in \mathrm{grassmannian}\ F\ V\ k$. -/
theorem exists_bijective_isCompl_grassmannian {k : ℕ} (hk : k ≤ Module.finrank F V) :
    ∃ ψ : Submodule F V → Submodule F V,
      Set.BijOn ψ (grassmannian F V k) (grassmannian F V (Module.finrank F V - k)) ∧
      ∀ A ∈ grassmannian F V k, IsCompl A (ψ A) := by
  obtain ⟨ψ, hbij, hcompl⟩ :=
    exists_bijective_isCompl_grassmannianLe (W := (⊤ : Submodule F V))
      (by simpa [finrank_top F V] using hk)
  refine ⟨ψ, by simpa [finrank_top F V] using hbij, fun A hA ↦ ?_⟩
  obtain ⟨hinf, hsup⟩ := hcompl A (by simpa using hA)
  exact IsCompl.of_eq hinf hsup

/-- Lower shadow of a single disjoint-subspace fiber: for $1 \le k$, $E \sqcap B = \bot$, and
$\dim_F B = k$, the lower shadow at rank $k$ of `disjointSubspaces (B ⊔ E) E k` equals
`disjointSubspaces (B ⊔ E) E (k - 1)`. -/
theorem subspaceLowerShadow_disjointSubspaces_sup {E B : Submodule F V} {k : ℕ}
    (hk : 1 ≤ k) (hEB : Disjoint E B) (hBdim : Module.finrank F B = k) :
    subspaceLowerShadow k (disjointSubspaces (B ⊔ E) E k) =
      disjointSubspaces (B ⊔ E) E (k - 1) := by
  ext G
  rw [mem_subspaceLowerShadow_iff, mem_disjointSubspaces_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hGdim, A, hA, hGA⟩
    rcases mem_disjointSubspaces_iff.mp hA with ⟨hABE, hEA, -⟩
    exact ⟨hGA.trans hABE, hEA.mono_right hGA, hGdim⟩
  · rintro ⟨hGBE, hEG, hGdim⟩
    refine ⟨hk, hGdim, ?_⟩
    have hGmem : G ∈ disjointSubspaces (B ⊔ E) E (k - 1) :=
      mem_disjointSubspaces_iff.mpr ⟨hGBE, hEG, hGdim⟩
    have hG'mem : projAlong E B G ∈ grassmannianLe B (k - 1) :=
      projAlong_mem_grassmannianLe hEB hGmem
    rcases mem_grassmannianLe_iff.mp hG'mem with ⟨hG'B, hG'dim⟩
    obtain ⟨ψ, -, hcompl⟩ :=
      exists_bijective_isCompl_grassmannianLe (W := B) (k := k - 1) (by omega)
    let L := ψ (projAlong E B G)
    have ⟨hinfL, hsupL⟩ := hcompl _ hG'mem
    have hLB : L ≤ B := le_sup_right.trans hsupL.le
    have hLdim : Module.finrank F L = 1 := by
      have hm := finrank_sup_add_finrank_inf_eq (projAlong E B G) L
      rw [hsupL, hinfL, finrank_bot, add_zero, hG'dim] at hm; omega
    let A := G ⊔ L
    have hAE_eq : A ⊔ E = B ⊔ E := by
      calc (G ⊔ L) ⊔ E = L ⊔ (G ⊔ E) := by simp [sup_assoc, sup_comm]
        _ = L ⊔ (projAlong E B G ⊔ E) := by rw [projAlong_sup_eq hGBE]
        _ = (projAlong E B G ⊔ L) ⊔ E := by simp [sup_left_comm, sup_comm]
        _ = B ⊔ E := by rw [hsupL]
    have hBEdim : Module.finrank F ↥(B ⊔ E) = k + Module.finrank F E := by
      have hm := finrank_sup_add_finrank_inf_eq B E
      rw [hEB.symm.eq_bot, finrank_bot, add_zero, hBdim] at hm; exact hm
    have hGL_mod := finrank_sup_add_finrank_inf_eq G L
    have hAE_mod := finrank_sup_add_finrank_inf_eq A E
    rw [hGdim, hLdim] at hGL_mod
    rw [hAE_eq, hBEdim] at hAE_mod
    have hAdim : Module.finrank F A = k := by dsimp only [A] at hAE_mod ⊢; omega
    have hAE0 : Module.finrank F ↥(A ⊓ E) = 0 := by omega
    have hEA : Disjoint E A := by
      rw [disjoint_iff_inf_le, inf_comm, finrank_eq_zero.mp hAE0]
    exact ⟨A, mem_disjointSubspaces_iff.mpr
      ⟨sup_le hGBE (hLB.trans le_sup_left), hEA, hAdim⟩, le_sup_left⟩

end DisjointSubspacesAndBijection

/-! ### 3. Private and Non-Private Subspaces -/

section PrivateSubspacesSemiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- $T$ is a *private subspace* of $F_0$ with respect to $\mathcal{F}$ if $F_0 \in \mathcal{F}$,
$T \le F_0$, and no member $F_1 \in \mathcal{F}$ distinct from $F_0$ contains $T$. -/
def IsPrivateSubspace (ℱ : Finset (Submodule R V)) (F₀ T : Submodule R V) : Prop :=
  F₀ ∈ ℱ ∧ T ≤ F₀ ∧ ∀ ⦃F₁⦄, F₁ ∈ ℱ → T ≤ F₁ → F₁ = F₀

/-- Definitional unfolding of `IsPrivateSubspace`. -/
theorem isPrivateSubspace_def (ℱ : Finset (Submodule R V)) (F₀ T : Submodule R V) :
    IsPrivateSubspace ℱ F₀ T =
      (F₀ ∈ ℱ ∧ T ≤ F₀ ∧ ∀ ⦃F₁⦄, F₁ ∈ ℱ → T ≤ F₁ → F₁ = F₀) := rfl

/-- Characterization of `IsPrivateSubspace`. -/
@[simp, grind =] theorem isPrivateSubspace_iff {ℱ : Finset (Submodule R V)}
    {F₀ T : Submodule R V} :
    IsPrivateSubspace ℱ F₀ T ↔
      F₀ ∈ ℱ ∧ T ≤ F₀ ∧ ∀ ⦃F₁⦄, F₁ ∈ ℱ → T ≤ F₁ → F₁ = F₀ := Iff.rfl

/-- `IsPrivateSubspace ℱ F₀ T` holds iff `containingSubfamily ℱ T = {F₀}`. -/
theorem isPrivateSubspace_iff_containingSubfamily_eq_singleton
    {ℱ : Finset (Submodule R V)} {F₀ T : Submodule R V} :
    IsPrivateSubspace ℱ F₀ T ↔ containingSubfamily ℱ T = {F₀} := by
  rw [isPrivateSubspace_iff, Finset.ext_iff]
  simp only [mem_containingSubfamily_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hF₀, hTF₀, huniq⟩ F₁ ↦ ⟨fun ⟨hF₁, hTF₁⟩ ↦ huniq hF₁ hTF₁,
      fun hEq ↦ by subst hEq; exact ⟨hF₀, hTF₀⟩⟩,
    fun hall ↦ ⟨((hall F₀).mpr rfl).1, ((hall F₀).mpr rfl).2,
      fun F₁ hF₁ hTF₁ ↦ (hall F₁).mp ⟨hF₁, hTF₁⟩⟩⟩

/-- Upward closure of private subspaces inside $F_0$: if $T_1 \le T_2 \le F_0$ and $T_1$ is private
in $F_0$, then $T_2$ is private in $F_0$. -/
theorem IsPrivateSubspace.mono_of_le {ℱ : Finset (Submodule R V)} {F₀ T₁ T₂ : Submodule R V}
    (h₁ : IsPrivateSubspace ℱ F₀ T₁) (h12 : T₁ ≤ T₂) (h2F : T₂ ≤ F₀) :
    IsPrivateSubspace ℱ F₀ T₂ :=
  ⟨h₁.1, h2F, fun _ hF' hT₂F' ↦ h₁.2.2 hF' (h12.trans hT₂F')⟩

/-- Complementary-sum private dichotomy in an antichain cover-free family: if $F_0 \in \mathcal{F}$
and $A \sqcup B = F_0$, then $|\mathcal{F}_A| = 1$ or $|\mathcal{F}_B| = 1$. -/
theorem card_containingSubfamily_eq_one_or_of_sup_eq {ℱ : Finset (Submodule R V)}
    (hanti : IsAntichain (· ≤ ·) (ℱ : Set (Submodule R V))) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ A B : Submodule R V} (hF₀ : F₀ ∈ ℱ) (hAB : A ⊔ B = F₀) :
    (containingSubfamily ℱ A).card = 1 ∨ (containingSubfamily ℱ B).card = 1 := by
  have hAF₀ : A ≤ F₀ := hAB ▸ le_sup_left
  have hBF₀ : B ≤ F₀ := hAB ▸ le_sup_right
  by_contra! hnot
  have hgtA : 1 < (containingSubfamily ℱ A).card :=
    Nat.lt_of_le_of_ne (card_containingSubfamily_pos_of_mem hF₀ hAF₀) hnot.1.symm
  have hgtB : 1 < (containingSubfamily ℱ B).card :=
    Nat.lt_of_le_of_ne (card_containingSubfamily_pos_of_mem hF₀ hBF₀) hnot.2.symm
  obtain ⟨F₁, hF₁mem, hF₁ne⟩ := Finset.exists_mem_ne hgtA F₀
  obtain ⟨F₂, hF₂mem, hF₂ne⟩ := Finset.exists_mem_ne hgtB F₀
  rcases mem_containingSubfamily_iff.mp hF₁mem with ⟨hF₁, hAF₁⟩
  rcases mem_containingSubfamily_iff.mp hF₂mem with ⟨hF₂, hBF₂⟩
  exact hℱ.not_le_inf_sup_inf_of_isAntichain hanti hF₀ hF₁ hF₂ hF₁ne.symm hF₂ne.symm
    (hAB.symm.le.trans (sup_le_sup (le_inf hAF₀ hAF₁) (le_inf hBF₀ hBF₂)))

end PrivateSubspacesSemiring

section PrivateSubspacesFiniteDimensional

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Uniform Grassmannian complementary-sum private dichotomy: for
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$ cover-free, $F_0 \in \mathcal{F}$, and
$A \sqcup B = F_0$, either $|\mathcal{F}_A| = 1$ or $|\mathcal{F}_B| = 1$. -/
theorem card_containingSubfamily_eq_one_or_of_subset_grassmannian
    {ℱ : Finset (Submodule F V)} {k : ℕ} (hℱ_unif : ℱ ⊆ grassmannian F V k)
    (hℱ : IsSubspaceCoverFree ℱ) {F₀ A B : Submodule F V} (hF₀ : F₀ ∈ ℱ) (hAB : A ⊔ B = F₀) :
    (containingSubfamily ℱ A).card = 1 ∨ (containingSubfamily ℱ B).card = 1 :=
  card_containingSubfamily_eq_one_or_of_sup_eq (isAntichain_of_subset_grassmannian hℱ_unif)
    hℱ hF₀ hAB

/-- Predicate form of the complementary-sum private dichotomy: if
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$ is cover-free, $F_0 \in \mathcal{F}$, and
$A \sqcup B = F_0$, then `IsPrivateSubspace ℱ F₀ A ∨ IsPrivateSubspace ℱ F₀ B`. -/
theorem isPrivateSubspace_or_of_sup_eq {ℱ : Finset (Submodule F V)} {k : ℕ}
    (hℱ_unif : ℱ ⊆ grassmannian F V k) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ A B : Submodule F V} (hF₀ : F₀ ∈ ℱ) (hAB : A ⊔ B = F₀) :
    IsPrivateSubspace ℱ F₀ A ∨ IsPrivateSubspace ℱ F₀ B := by
  rcases card_containingSubfamily_eq_one_or_of_subset_grassmannian hℱ_unif hℱ hF₀ hAB with hA | hB
  · exact Or.inl (isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr
      ((card_containingSubfamily_eq_one_iff_eq_singleton hF₀ (hAB ▸ le_sup_left)).mp hA))
  · exact Or.inr (isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr
      ((card_containingSubfamily_eq_one_iff_eq_singleton hF₀ (hAB ▸ le_sup_right)).mp hB))

/-- The family $M_t(F_0)$ of private $t$-dimensional subspaces of $F_0$ with respect to
$\mathcal{F}$. -/
noncomputable def privateSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ : Submodule F V) :
    Finset (Submodule F V) :=
  ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ IsPrivateSubspace ℱ F₀ T)).toFinset

/-- Definitional unfolding of `privateSubspaces`. -/
theorem privateSubspaces_def (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ : Submodule F V) :
    privateSubspaces ℱ t F₀ =
      ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ IsPrivateSubspace ℱ F₀ T)).toFinset := rfl

/-- Membership characterization of `privateSubspaces ℱ t F₀`. -/
@[simp, grind =] theorem mem_privateSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} :
    T ∈ privateSubspaces ℱ t F₀ ↔
      T ∈ grassmannianLe F₀ t ∧ IsPrivateSubspace ℱ F₀ T := by simp [privateSubspaces_def]

/-- The family $N_t(F_0)$ of non-private $t$-dimensional subspaces of $F_0$ with respect to
$\mathcal{F}$. -/
noncomputable def nonPrivateSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ : Submodule F V) : Finset (Submodule F V) :=
  ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ ¬ IsPrivateSubspace ℱ F₀ T)).toFinset

/-- Definitional unfolding of `nonPrivateSubspaces`. -/
theorem nonPrivateSubspaces_def (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ : Submodule F V) :
    nonPrivateSubspaces ℱ t F₀ =
      ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ ¬ IsPrivateSubspace ℱ F₀ T)).toFinset := rfl

/-- Membership characterization of `nonPrivateSubspaces ℱ t F₀`. -/
@[simp, grind =] theorem mem_nonPrivateSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} :
    T ∈ nonPrivateSubspaces ℱ t F₀ ↔
      T ∈ grassmannianLe F₀ t ∧ ¬ IsPrivateSubspace ℱ F₀ T := by simp [nonPrivateSubspaces_def]

/-- `privateSubspaces ℱ t F₀` and `nonPrivateSubspaces ℱ t F₀` are disjoint. -/
theorem disjoint_privateSubspaces_nonPrivateSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ : Submodule F V) :
    Disjoint (privateSubspaces ℱ t F₀) (nonPrivateSubspaces ℱ t F₀) := by
  rw [Finset.disjoint_left]; intro T h₁ h₂
  exact (mem_nonPrivateSubspaces_iff.mp h₂).2 (mem_privateSubspaces_iff.mp h₁).2

/-- `privateSubspaces ℱ t F₀` and `nonPrivateSubspaces ℱ t F₀` partition `grassmannianLe F₀ t`. -/
theorem privateSubspaces_union_nonPrivateSubspaces [DecidableEq (Submodule F V)]
    (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ : Submodule F V) :
    privateSubspaces ℱ t F₀ ∪ nonPrivateSubspaces ℱ t F₀ = grassmannianLe F₀ t := by
  ext T; simp only [Finset.mem_union, mem_privateSubspaces_iff, mem_nonPrivateSubspaces_iff]; tauto

/-- Cardinality partition: $|M_t(F_0)| + |N_t(F_0)| = \binom{\dim_F F_0}{t}_{|F|}$. -/
theorem card_privateSubspaces_add_card_nonPrivateSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ : Submodule F V) :
    (privateSubspaces ℱ t F₀).card + (nonPrivateSubspaces ℱ t F₀).card =
      qBinom (Nat.card F) (Module.finrank F F₀) t := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_privateSubspaces_nonPrivateSubspaces ℱ t F₀),
    privateSubspaces_union_nonPrivateSubspaces, card_grassmannianLe]

/-- For a $(2t)$-uniform cover-free family $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$
and $F_0 \in \mathcal{F}$, the non-private $t$-subspace family $N_t(F_0)$ is intersecting. -/
theorem isIntersectingFamily_nonPrivateSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    IsIntersectingFamily (nonPrivateSubspaces ℱ t F₀ : Set (Submodule F V)) := by
  rw [isIntersectingFamily_iff]
  intro A hA B hB hbot
  rcases mem_nonPrivateSubspaces_iff.mp hA with ⟨hAg, hAnot⟩
  rcases mem_nonPrivateSubspaces_iff.mp hB with ⟨hBg, hBnot⟩
  rcases mem_grassmannianLe_iff.mp hAg with ⟨hAF₀, hAdim⟩
  rcases mem_grassmannianLe_iff.mp hBg with ⟨hBF₀, hBdim⟩
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₀)
  have hmod := finrank_sup_add_finrank_inf_eq A B
  rw [hbot, finrank_bot, add_zero, hAdim, hBdim] at hmod
  have hAB : A ⊔ B = F₀ := eq_of_le_of_finrank_eq (sup_le hAF₀ hBF₀) (by omega)
  exact (isPrivateSubspace_or_of_sup_eq hℱ_unif hℱ hF₀ hAB).elim hAnot hBnot

/-- Sharp upper bound on non-private $t$-subspaces: for $1 \le t$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and $F_0 \in \mathcal{F}$,
$|N_t(F_0)| \le \binom{2t - 1}{t - 1}_{|F|}$. -/
theorem card_nonPrivateSubspaces_le {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (nonPrivateSubspaces ℱ t F₀).card ≤ qBinom (Nat.card F) (2 * t - 1) (t - 1) := by
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₀)
  have hInt := isIntersectingFamily_nonPrivateSubspaces hℱ_unif hℱ hF₀
  let 𝒩₀ : Set (Submodule F F₀) :=
    {U : Submodule F F₀ | U.map F₀.subtype ∈ nonPrivateSubspaces ℱ t F₀}
  have hsz : ∀ ⦃U⦄, U ∈ 𝒩₀ → Module.finrank F U = t := fun U hU ↦
    (finrank_map_subtype_eq F₀ U).symm.trans
      (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hU).1).2
  have hint₀ : IsIntersectingFamily 𝒩₀ := by
    rw [isIntersectingFamily_iff]
    intro U₁ hU₁ U₂ hU₂ hbot
    apply isIntersectingFamily_iff.mp hInt hU₁ hU₂
    rw [← map_inf F₀.subtype F₀.injective_subtype, hbot, Submodule.map_bot]
  have hcard_eq : (nonPrivateSubspaces ℱ t F₀).card = Nat.card 𝒩₀ := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun A ↦ ⟨A.1.comap F₀.subtype, ?_⟩
        invFun := fun U ↦ ⟨U.1.map F₀.subtype, U.2⟩
        left_inv := fun A ↦ Subtype.ext (by
          dsimp only
          rw [map_comap_eq, range_subtype, inf_eq_right.mpr
            (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp A.2).1).1])
        right_inv := fun U ↦ Subtype.ext (comap_map_eq_of_injective F₀.injective_subtype U.1) }
    change (A.1.comap F₀.subtype).map F₀.subtype ∈ nonPrivateSubspaces ℱ t F₀
    rw [map_comap_eq, range_subtype, inf_eq_right.mpr
      (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp A.2).1).1]
    exact A.2
  rw [hcard_eq]
  have hle := natCard_le_qBinom_pred_of_isIntersectingFamily (F := F) (V := F₀) ht
    (by omega : 2 * t ≤ Module.finrank F F₀) hsz hint₀
  rwa [hF₀dim] at hle

/-- Sharp lower bound on private $t$-subspaces: for $1 \le t$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and $F_0 \in \mathcal{F}$,
$|F|^t \binom{2t - 1}{t}_{|F|} \le |M_t(F_0)|$. -/
theorem pow_mul_qBinom_le_card_privateSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (Nat.card F) ^ t * qBinom (Nat.card F) (2 * t - 1) t ≤ (privateSubspaces ℱ t F₀).card := by
  have hsum := card_privateSubspaces_add_card_nonPrivateSubspaces ℱ t F₀
  rw [mem_grassmannian_iff.mp (hℱ_unif hF₀)] at hsum
  have hrec := qBinom_succ_succ (Nat.card F) (2 * t - 1) (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t), Nat.sub_add_cancel ht] at hrec
  have hN := card_nonPrivateSubspaces_le ht hℱ_unif hℱ hF₀
  omega

/-- Equality in the private $t$-subspace lower bound holds iff
$|N_t(F_0)| = \binom{2t - 1}{t - 1}_{|F|}$. -/
theorem card_privateSubspaces_eq_iff_card_nonPrivateSubspaces_eq {ℱ : Finset (Submodule F V)}
    {t : ℕ} (ht : 1 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (privateSubspaces ℱ t F₀).card = (Nat.card F) ^ t * qBinom (Nat.card F) (2 * t - 1) t ↔
      (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1) := by
  have hsum := card_privateSubspaces_add_card_nonPrivateSubspaces ℱ t F₀
  rw [mem_grassmannian_iff.mp (hℱ_unif hF₀)] at hsum
  have hrec := qBinom_succ_succ (Nat.card F) (2 * t - 1) (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t), Nat.sub_add_cancel ht] at hrec
  omega

end PrivateSubspacesFiniteDimensional

/-! ### 4. Concrete Witnesses and Compiling Counterexamples for Section 2 Errata -/

section ShadowsWitnessesAndErrata

private theorem finThreeCoordSplit :
    let e : Fin 3 → (Fin 3 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 3)
    let E : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 0}
    let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
    Module.finrank (ZMod 2) E = 1 ∧ Module.finrank (ZMod 2) W = 2 ∧
      Disjoint E W ∧ IsCompl E W := by
  intro e E W
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hEdim : Module.finrank (ZMod 2) E = 1 :=
    finrank_span_singleton (by intro h; have h0 := congrFun h 0; simp [e, Pi.basisFun_apply] at h0)
  have hWdim : Module.finrank (ZMod 2) W = 2 := by
    have hsurj : Function.Surjective
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0) := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top (ZMod 2) (ZMod 2), Module.finrank_self,
      hVdim] at hrn
    dsimp only [W]; omega
  have hEW : Disjoint E W := by
    rw [disjoint_iff_inf_le]; intro v ⟨hvE, hvW⟩
    rcases mem_span_singleton.mp hvE with ⟨a, rfl⟩
    have ha0 : a = 0 := by simpa [W, e, Pi.basisFun_apply] using hvW
    subst ha0; simp
  have hEWtop : E ⊔ W = ⊤ := eq_top_of_finrank_eq <| by
    have hm := finrank_sup_add_finrank_inf_eq E W
    rw [hEW.eq_bot, finrank_bot, add_zero, hEdim, hWdim] at hm; omega
  exact ⟨hEdim, hWdim, hEW, IsCompl.of_eq hEW.eq_bot hEWtop⟩

/-- Positive witness for `IsSubspaceCoverFree`, `privateSubspaces`, and `nonPrivateSubspaces` over
$\mathbb{F}_2$: on $(\mathbb{Z}/2\mathbb{Z})^3$ ($k = 2, t = 1$), the three planes containing
$\langle e_0 \rangle$ satisfy $|\mathcal{F}| = 3$, $|M_1(F_0)| = 2$, and $|N_1(F_0)| = 1$. -/
theorem exists_isSubspaceCoverFree_fin_three_zmod_two :
    ∃ (ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (F₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 2 ∧ ℱ.card = 3 ∧ IsSubspaceCoverFree ℱ ∧
      F₀ ∈ ℱ ∧ (privateSubspaces ℱ 1 F₀).card = 2 ∧ (nonPrivateSubspaces ℱ 1 F₀).card = 1 := by
  classical
  let e : Fin 3 → (Fin 3 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 3)
  let E : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 0}
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
  obtain ⟨hEdim, hWdim, hEW, -⟩ := finThreeCoordSplit
  change Module.finrank (ZMod 2) E = 1 at hEdim
  change Module.finrank (ZMod 2) W = 2 at hWdim
  change Disjoint E W at hEW
  let 𝒮 := grassmannianLe W 1
  have h𝒮 : IsQSteinerSystemOn 1 1 W 𝒮 := isQSteinerSystemOn_grassmannianLe_self le_rfl (by omega)
  let ℱ := 𝒮.image (fun S ↦ E ⊔ S)
  obtain ⟨hℱ_sub, hℱ_cf, hℱ_card⟩ := h𝒮.isSubspaceCoverFree_image_sup hEW hEdim
  have hℱ_card3 : ℱ.card = 3 := by
    rw [hℱ_card, Nat.card_zmod 2, hWdim, qBinom_self, Nat.div_one, qBinom_one_right]; decide
  obtain ⟨S₀, hS₀⟩ := grassmannianLe_nonempty (W := W) (k := 1) (by omega)
  let F₀ := E ⊔ S₀
  have hF₀ : F₀ ∈ ℱ := Finset.mem_image_of_mem _ hS₀
  have hM_ge : 2 ≤ (privateSubspaces ℱ 1 F₀).card := by
    have h := pow_mul_qBinom_le_card_privateSubspaces (t := 1) le_rfl hℱ_sub hℱ_cf hF₀
    rw [Nat.card_zmod 2, pow_one, qBinom_self, mul_one] at h
    exact h
  have hEN : E ∈ nonPrivateSubspaces ℱ 1 F₀ := by
    refine mem_nonPrivateSubspaces_iff.mpr ⟨mem_grassmannianLe_iff.mpr ⟨le_sup_left, hEdim⟩, ?_⟩
    intro hpriv
    obtain ⟨F₁, hF₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < ℱ.card) F₀
    rcases Finset.mem_image.mp hF₁ with ⟨S₁, -, rfl⟩
    exact hne (hpriv.2.2 hF₁ le_sup_left)
  have hN_pos : 1 ≤ (nonPrivateSubspaces ℱ 1 F₀).card := Finset.card_pos.mpr ⟨E, hEN⟩
  have hsum := card_privateSubspaces_add_card_nonPrivateSubspaces ℱ 1 F₀
  rw [mem_grassmannian_iff.mp (hℱ_sub hF₀), Nat.card_zmod 2, qBinom_one_right] at hsum
  have hsum3 : (privateSubspaces ℱ 1 F₀).card + (nonPrivateSubspaces ℱ 1 F₀).card = 3 := by
    simpa using hsum
  exact ⟨ℱ, F₀, hℱ_sub, hℱ_card3, hℱ_cf, hF₀, by omega, by omega⟩

/-- Compiling counterexample over $\mathbb{F}_2$ ($q = 2, k = 2, n = 3 = 2k - 1$) at the lower
endpoint of $2k - 1 \le n \le 2k$: the full plane Grassmannian
$\mathcal{H} = \mathrm{grassmannian}\ (\mathbb{Z}/2\mathbb{Z})\ (\mathrm{Fin}\ 3 \to
\mathbb{Z}/2\mathbb{Z})\ 2$ is intersecting and attains $|\mathcal{H}| = \binom{2k - 1}{k}_2 = 7 >
3 = \binom{n - 1}{k - 1}_2$, while $n \not> 2k$, $n \ne 2k$, and $\mathcal{H}$ is not a star
family. -/
theorem ekr_middle_minus_one_equality_counterexample_zmod_two :
    let ℋ := grassmannian (ZMod 2) (Fin 3 → ZMod 2) 2
    ℋ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 2 ∧
    IsIntersectingFamily (ℋ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) ∧
    ℋ.card = qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 ∧
    qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) (2 - 1) < ℋ.card ∧
    ¬ (2 * 2 < Module.finrank (ZMod 2) (Fin 3 → ZMod 2)) ∧
    Module.finrank (ZMod 2) (Fin 3 → ZMod 2) ≠ 2 * 2 ∧
    ¬ IsStarSubspaceFamily (ℋ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  intro ℋ
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hInt : IsIntersectingFamily (ℋ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
    rw [isIntersectingFamily_iff]
    intro A hA B hB hbot
    have hAdim := mem_grassmannian_iff.mp hA
    have hBdim := mem_grassmannian_iff.mp hB
    have hm := finrank_sup_add_finrank_inf_eq A B
    have hle : Module.finrank (ZMod 2) ↥(A ⊔ B) ≤ 3 :=
      (Submodule.finrank_le (A ⊔ B)).trans hVdim.le
    rw [hbot, finrank_bot, add_zero, hAdim, hBdim] at hm; omega
  have hcard : ℋ.card = qBinom (Nat.card (ZMod 2)) (2 * 2 - 1) 2 := by
    rw [card_grassmannian, hVdim]
  have hgt :
      qBinom (Nat.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) (2 - 1) < ℋ.card := by
    rw [card_grassmannian, hVdim, Nat.card_zmod 2,
      qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3), qBinom_two_three_one, qBinom_one_right]
    decide
  have hnotStar : ¬ IsStarSubspaceFamily (ℋ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
    rw [isStarSubspaceFamily_iff]
    rintro ⟨L, hLdim, hLsub⟩
    have hsub : ℋ ⊆ containingSubspaces L 2 := fun A hA ↦
      mem_containingSubspaces_iff.mpr ⟨hLsub hA, mem_grassmannian_iff.mp hA⟩
    have hle := Finset.card_le_card hsub
    rw [card_containingSubspaces (by omega), card_grassmannian, hVdim, hLdim, Nat.card_zmod 2,
      qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3), qBinom_two_three_one, qBinom_one_right] at hle
    revert hle; decide
  exact ⟨Finset.Subset.refl _, hInt, hcard, hgt, by omega, by omega, hnotStar⟩

/-- Compiling counterexample over $\mathbb{F}_2$ ($q = 2, n = 3, k = 2, m = 1 \in \mathbb{Z}^+$)
showing that the fiber-shadow inequality fails at $m = k - 1$: $\mathcal{H} = \emptyset$ satisfies
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ 2$, fiber closure, and
$|\mathcal{H}| = 2^2 \binom{1}{2}_2 = 0$, while $|\Delta\mathcal{H}| = 0 < 2 = 2^1
\binom{1}{1}_2$. -/
theorem disjointShadow_empty_counterexample_zmod_two :
    ∃ (E W : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      Module.finrank (ZMod 2) E = 1 ∧ Module.finrank (ZMod 2) W = 2 ∧ IsCompl E W ∧
      let ℋ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := ∅
      ℋ ⊆ disjointSubspaces ⊤ E 2 ∧
      (∀ A ∈ ℋ, disjointSubspaces (A ⊔ E) E 2 ⊆ ℋ) ∧
      (ℋ.card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ 2 * realQBinom (Nat.card (ZMod 2) : ℝ) 1 2 ∧
      ((subspaceLowerShadow 2 ℋ).card : ℝ) <
        (Nat.card (ZMod 2) : ℝ) ^ (2 - 1) * realQBinom (Nat.card (ZMod 2) : ℝ) 1 (2 - 1) := by
  let e : Fin 3 → (Fin 3 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 3)
  let E : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 0}
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
  obtain ⟨hEdim, hWdim, -, hcompl⟩ := finThreeCoordSplit
  refine ⟨E, W, hEdim, hWdim, hcompl, Finset.empty_subset _,
    fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_, ?_⟩
  · rw [Finset.card_empty, Nat.card_zmod 2, Nat.cast_zero, Nat.cast_ofNat,
      show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, realQBinom_natCast (by norm_num : (1 : ℝ) < 2),
      qBinom_eq_zero_of_lt _ (by decide : 1 < 2), mul_zero]
  · rw [subspaceLowerShadow_empty, Finset.card_empty, Nat.card_zmod 2, Nat.cast_zero,
      Nat.cast_ofNat, realQBinom_one_right]
    norm_num

/-- Compiling counterexample over $\mathbb{F}_2$ ($q = 2, n = 3, k = 1$) showing that equality in
the fiber-shadow bound at $k = 1$ fails to force $m \in \mathbb{Z}^+$ or the subspace
representation even when $\mathcal{H} \ne \emptyset$ and $1 < m$: the union $\mathcal{H}$ of two
fibers over lines in $W$ has $|\mathcal{H}| = 4 = 2^1 \binom{m}{1}_2$ with $1 < m < 2$ and
$|\Delta\mathcal{H}| = 1 = 2^0 \binom{m}{0}_2$, yet $m$ is not an integer and no subspace
$M \le W$ represents $\mathcal{H}$. -/
theorem disjointShadow_rank_one_equality_counterexample_zmod_two :
    ∃ (E W : Submodule (ZMod 2) (Fin 3 → ZMod 2))
      (ℋ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2))) (m : ℝ),
      Module.finrank (ZMod 2) E = 1 ∧ Module.finrank (ZMod 2) W = 2 ∧ IsCompl E W ∧
      1 < m ∧ m < 2 ∧ ℋ.Nonempty ∧ ℋ ⊆ disjointSubspaces ⊤ E 1 ∧
      (∀ A ∈ ℋ, disjointSubspaces (A ⊔ E) E 1 ⊆ ℋ) ∧
      (ℋ.card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ 1 * realQBinom (Nat.card (ZMod 2) : ℝ) m 1 ∧
      ((subspaceLowerShadow 1 ℋ).card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ (1 - 1) * realQBinom (Nat.card (ZMod 2) : ℝ) m (1 - 1) ∧
      (∀ d : ℤ, (d : ℝ) ≠ m) ∧
      (∀ M : Submodule (ZMod 2) (Fin 3 → ZMod 2), M ≤ W →
        ℋ ≠ (grassmannianLe M 1).biUnion (fun B ↦ disjointSubspaces (B ⊔ E) E 1)) := by
  classical
  let e : Fin 3 → (Fin 3 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 3)
  let E : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 0}
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
  obtain ⟨hEdim, hWdim, hEW, hcompl⟩ := finThreeCoordSplit
  let B₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 1}
  let B₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {e 2}
  have hB₁W : B₁ ∈ grassmannianLe W 1 := mem_grassmannianLe_iff.mpr
    ⟨span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [W, e, Pi.basisFun_apply]),
      finrank_span_singleton
        (by intro h; have h1 := congrFun h 1; simp [e, Pi.basisFun_apply] at h1)⟩
  have hB₂W : B₂ ∈ grassmannianLe W 1 := mem_grassmannianLe_iff.mpr
    ⟨span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [W, e, Pi.basisFun_apply]),
      finrank_span_singleton
        (by intro h; have h2 := congrFun h 2; simp [e, Pi.basisFun_apply] at h2)⟩
  have hBne : B₁ ≠ B₂ := fun hEq ↦ by
    have hmem : e 1 ∈ B₂ := hEq ▸ subset_span (Set.mem_singleton _)
    rcases mem_span_singleton.mp hmem with ⟨a, ha⟩
    have h1 := congrFun ha 1; simp [e, Pi.basisFun_apply] at h1
  let ℋ := disjointSubspaces (B₁ ⊔ E) E 1 ∪ disjointSubspaces (B₂ ⊔ E) E 1
  have hcard1 : (disjointSubspaces (B₁ ⊔ E) E 1).card = 2 := by
    rw [card_disjointSubspaces_sup (hEW.mono_right (mem_grassmannianLe_iff.mp hB₁W).1)
      (mem_grassmannianLe_iff.mp hB₁W).2, Nat.card_zmod 2, hEdim]; rfl
  have hcard2 : (disjointSubspaces (B₂ ⊔ E) E 1).card = 2 := by
    rw [card_disjointSubspaces_sup (hEW.mono_right (mem_grassmannianLe_iff.mp hB₂W).1)
      (mem_grassmannianLe_iff.mp hB₂W).2, Nat.card_zmod 2, hEdim]; rfl
  have hℋ_card : ℋ.card = 4 := by
    rw [Finset.card_union_of_disjoint
      (disjoint_disjointSubspaces_of_ne hEW hB₁W hB₂W hBne), hcard1, hcard2]
  have hℋ_nonempty : ℋ.Nonempty := Finset.card_pos.mp (by omega)
  have hℋ_sub : ℋ ⊆ disjointSubspaces ⊤ E 1 := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA1 | hA2
    · rcases mem_disjointSubspaces_iff.mp hA1 with ⟨_, hEA, hAdim⟩
      exact mem_disjointSubspaces_iff.mpr ⟨le_top, hEA, hAdim⟩
    · rcases mem_disjointSubspaces_iff.mp hA2 with ⟨_, hEA, hAdim⟩
      exact mem_disjointSubspaces_iff.mpr ⟨le_top, hEA, hAdim⟩
  have hℋ_closed : ∀ A ∈ ℋ, disjointSubspaces (A ⊔ E) E 1 ⊆ ℋ := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA1 | hA2
    · rw [disjointSubspaces_sup_eq (hEW.mono_right (mem_grassmannianLe_iff.mp hB₁W).1)
        (mem_grassmannianLe_iff.mp hB₁W).2 hA1]
      exact Finset.subset_union_left
    · rw [disjointSubspaces_sup_eq (hEW.mono_right (mem_grassmannianLe_iff.mp hB₂W).1)
        (mem_grassmannianLe_iff.mp hB₂W).2 hA2]
      exact Finset.subset_union_right
  have hq2 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨m, hm0, hm_eq⟩ := exists_realQBinom_eq hq2 (by decide : 1 ≤ 1) (y := 2) (by norm_num)
  have hm1 : 1 < m := by
    rw [← realQBinom_lt_iff_lt hq2 (by decide : 1 ≤ 1) (by norm_num : ((1 - 1 : ℕ) : ℝ) ≤ 1) hm0,
      hm_eq, realQBinom_one_right]
    norm_num
  have hm2 : m < 2 := by
    rw [← realQBinom_lt_iff_lt hq2 (by decide : 1 ≤ 1) hm0 (by norm_num : ((1 - 1 : ℕ) : ℝ) ≤ 2),
      hm_eq, realQBinom_one_right]
    norm_num
  refine ⟨E, W, ℋ, m, hEdim, hWdim, hcompl, hm1, hm2, hℋ_nonempty,
    hℋ_sub, hℋ_closed, ?_, ?_, ?_, ?_⟩
  · rw [hℋ_card, Nat.card_zmod 2, Nat.cast_ofNat, Nat.cast_ofNat, pow_one, hm_eq]; norm_num
  · rw [subspaceLowerShadow_one_of_nonempty hℋ_nonempty, Finset.card_singleton, Nat.card_zmod 2,
      Nat.cast_one, Nat.sub_self, pow_zero, realQBinom_zero_right, mul_one]
  · intro d hd; subst hd
    have h1 : (1 : ℤ) < d := by exact_mod_cast hm1
    have h2 : d < (2 : ℤ) := by exact_mod_cast hm2
    omega
  · intro M hMW hEq
    have hEM : Disjoint E M := hEW.mono_right hMW
    rw [← disjointSubspaces_eq_biUnion hEM 1] at hEq
    have hcardM := congrArg Finset.card hEq
    rw [hℋ_card, card_disjointSubspaces le_sup_right 1, Nat.card_zmod 2, hEdim, mul_one,
      pow_one] at hcardM
    have hMEdim := finrank_sup_add_finrank_inf_eq M E
    rw [hEM.symm.eq_bot, finrank_bot, add_zero, hEdim] at hMEdim
    have hsub : Module.finrank (ZMod 2) ↥(M ⊔ E) - 1 = Module.finrank (ZMod 2) M := by omega
    rw [hsub] at hcardM
    have hMle : Module.finrank (ZMod 2) M ≤ 2 := (finrank_mono hMW).trans hWdim.le
    rcases (by omega : Module.finrank (ZMod 2) M = 0 ∨ Module.finrank (ZMod 2) M = 1 ∨
        Module.finrank (ZMod 2) M = 2) with h0 | h1 | h2
    · rw [h0, qBinom_eq_zero_of_lt _ (by decide : 0 < 1)] at hcardM; omega
    · rw [h1, qBinom_self] at hcardM; omega
    · rw [h2, qBinom_one_right] at hcardM; revert hcardM; decide

end ShadowsWitnessesAndErrata

end Papers.arxiv_2407_20614
