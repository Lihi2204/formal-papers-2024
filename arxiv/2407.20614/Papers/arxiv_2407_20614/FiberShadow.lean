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

public import PaperLib.LinearAlgebra.FiniteDimensional.ChowdhuryPatkos
public import Papers.arxiv_2407_20614.Shadows

/-!
# Co-Shadow Rigidity, Fiber-Closed Projections, and the Repaired Fiber-Shadow Lemma

This module bridges the paper-level subspace shadow operators of `Papers.arxiv-2407.20614.Shadows`
with the general Chowdhury–Patkós co-shadow and subspace Lovász lower-shadow theorems of
`PaperLib.LinearAlgebra.FiniteDimensional.ChowdhuryPatkos`, and establishes the repaired
fiber-shadow inequality and equality characterization (Lemma 2.7) for *On cover-free families of
finite vector spaces* (`arXiv:2407.20614`):

- **Shadow bridges and Chowdhury–Patkós / Lovász theorems in Grassmannian vocabulary**:
  identifications of `subspaceUpperShadow` and `subspaceUpperShadowOn` with
  `Submodule.subspaceCoShadow`, and of `subspaceLowerShadow` and
  `subspaceLowerShadowOn` with `Submodule.subspaceShadow`, yielding Theorem 2.2 and the subspace
  Lovász lower-shadow bound and equality rigidity in both ambient
  (`grassmannian F V k`) and relative (`grassmannianLe W k`) forms.
- **Complementary projection decomposition of fiber-closed disjoint-subspace families**: for
  $E \sqcap W = \bot$ and any fiber-closed subfamily
  $\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ (W \sqcup E)\ E\ k$, projecting onto $W$ along
  $E$ expresses $\mathcal{H}$ as the disjoint union of fibers of size $|F|^{k \dim_F E}$ over
  $\mathcal{B} = \varphi_{E, W}(\mathcal{H}) \subseteq \mathrm{grassmannianLe}\ W\ k$ and expresses
  $\Delta\mathcal{H}$ (for $k \ge 1$) as the disjoint union of fibers of size
  $|F|^{(k - 1) \dim_F E}$ over $\Delta_W\mathcal{B}$, so
  $|\mathcal{H}| = |F|^{k \dim_F E} |\mathcal{B}|$ and
  $|\Delta\mathcal{H}| = |F|^{(k - 1) \dim_F E} |\Delta_W\mathcal{B}|$.
- **Sharp repaired Lemma 2.7**: for $\dim_F E = 1$ (with complement $W$ satisfying
  $E \oplus W = V$, or directly for $E \in \mathrm{grassmannian}\ F\ V\ 1$), $k \ge 1$, real
  $m \ge k$, and fiber-closed $\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ k$ of size
  $|\mathcal{H}| = q^k \binom{m}{k}_q$, one has $|\Delta\mathcal{H}| \ge q^{k - 1} \binom{m}{k -
  1}_q$; moreover, when $k \ge 2$, equality holds if and only if $m = m_0 \in \mathbb{N}$ ($m_0 \ge
  k$) and $\mathcal{H}$ is the union of fibers over $\mathrm{grassmannianLe}\ M\ k$ (equivalently,
  $\mathcal{H} = \mathrm{disjointSubspaces}\ (M \sqcup E)\ E\ k$) for an $m_0$-dimensional subspace
  $M \le W$.
- **Concrete attainment witness over $\mathbb{F}_2$**: an explicit $4$-element fiber-closed family
  of planes on $(\mathbb{Z}/2\mathbb{Z})^4$ ($k = 2, m = 2$) attaining $|\Delta\mathcal{H}| = 6 =
  2^1 \binom{2}{1}_2$.

## Main declarations

- `subspaceUpperShadow_eq_subspaceCoShadow`,
  `subspaceUpperShadowOn_eq_subspaceUpperShadow_of_le`,
  `subspaceLowerShadow_eq_subspaceShadow`,
  `subspaceLowerShadowOn_eq_subspaceShadow_of_le`: bridges between paper shadow operators
  and `PaperLib` shadow operators.
- `card_subspaceUpperShadow_le_realQBinom`,
  `card_subspaceUpperShadow_eq_realQBinom_iff`,
  `card_subspaceUpperShadowOn_le_realQBinom`,
  `card_subspaceUpperShadowOn_eq_realQBinom_iff`: Theorem 2.2 in ambient
  and relative Grassmannian forms.
- `realQBinom_le_card_subspaceLowerShadow`,
  `card_subspaceLowerShadow_eq_realQBinom_iff`,
  `realQBinom_le_card_subspaceLowerShadowOn`,
  `card_subspaceLowerShadowOn_eq_realQBinom_iff`: ambient and relative subspace Lovász
  lower-shadow bounds and equality characterizations.
- `eq_biUnion_projAlong_of_disjoint_closed`,
  `card_eq_pow_mul_card_image_projAlong`,
  `subspaceLowerShadow_eq_biUnion_of_disjoint_closed`,
  `card_subspaceLowerShadow_eq_pow_mul_of_disjoint_closed`,
  `subspaceLowerShadow_disjointSubspaces_sup_of_le`: exact projection-fiber decompositions
  of $\mathcal{H}$ and $\Delta\mathcal{H}$.
- `pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed`,
  `pow_mul_realQBinom_le_card_subspaceLowerShadow_of_mem_grassmannian_one`,
  `card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed`,
  `card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_eq_disjointSubspaces`: repaired
  Lemma 2.7 lower bound and equality characterizations.
- `exists_fiberShadow_attainment_zmod_two_fin_four`: concrete attainment and non-tautology
  witness on $(\mathbb{Z}/2\mathbb{Z})^4$.

## Source correspondence

- `main.tex`:
  - Theorem 2.2 (`\label{k+1}`, `lines 250–256`):
    `card_subspaceUpperShadow_le_realQBinom`,
    `card_subspaceUpperShadow_eq_realQBinom_iff`,
    `card_subspaceUpperShadowOn_le_realQBinom`, and
    `card_subspaceUpperShadowOn_eq_realQBinom_iff`.
  - Lemma 2.7 (`\label{l900}`, `lines 336–412`):
    projection-fiber cardinality identities (`lines 346–353`, `393`, `411`) are
    `eq_biUnion_projAlong_of_disjoint_closed`,
    `card_eq_pow_mul_card_image_projAlong`,
    `subspaceLowerShadow_eq_biUnion_of_disjoint_closed`,
    `card_subspaceLowerShadow_eq_pow_mul_of_disjoint_closed`, and
    `subspaceLowerShadow_disjointSubspaces_sup_of_le`; the repaired shadow inequality
    (`line 340`, `\eqref{eq80}`) is
    `pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed` and
    `pow_mul_realQBinom_le_card_subspaceLowerShadow_of_mem_grassmannian_one`; and the
    repaired equality characterization (`line 342`) is
    `card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed` and
    `card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_eq_disjointSubspaces`.

## Formalization Notes

Lemma 2.7 (`\label{l900}`, `main.tex` lines 336–343) omits two hypotheses, both certified by
compiling counterexamples in `Papers.arxiv-2407.20614.Shadows`:
- **Erratum 2(a) — omitted hypothesis $k \le m$**: at $m = k - 1$ (e.g. $q = 2, n = 3, k = 2, m =
  1$), $\mathcal{H} = \emptyset$ satisfies $|\mathcal{H}| = q^k \binom{k - 1}{k}_q = 0$ and vacuous
  fiber closure yet $|\Delta\mathcal{H}| = 0 < q^{k - 1} = q^{k - 1} \binom{k - 1}{k - 1}_q$; see
  `disjointShadow_empty_counterexample_zmod_two`. Imposing `(k : ℝ) ≤ m` repairs the
  lower-shadow inequality for all $k \ge 1$.
- **Erratum 2(b) — omitted hypothesis $2 \le k$ in the equality characterization**: at $k = 1$,
  every nonempty fiber-closed $\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ 1$ has
  $\Delta\mathcal{H} = \{\bot\}$ of size $1 = q^0 \binom{m}{0}_q$, including when $m \notin
  \mathbb{Z}$ and $\mathcal{H}$ is the union of two line fibers in $(\mathbb{Z}/2\mathbb{Z})^3$; see
  `disjointShadow_rank_one_equality_counterexample_zmod_two`. Imposing `2 ≤ k` (together
  with `(k : ℝ) ≤ m`) restores the exact Grassmannian-fiber equality characterization. Downstream
  Section 3 (`main.tex` lines 1192–1215) applies Lemma 2.7 exclusively at $k = t \ge 2$ with
  $\Omega_t(E)$ nonempty of size $\ge q^t$ ($m_E \ge t = k$).
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule Real

/-! ### 1. Shadow Bridges and Theorem 2.2 in Grassmannian Vocabulary -/

section ShadowBridgesAndTheorem22

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma exists_le_and_le_and_finrank_eq_of_le {u a : Submodule F V} (hua : u ≤ a) {h : ℕ}
    (huh : Module.finrank F u ≤ h) (hha : h ≤ Module.finrank F a) :
    ∃ w : Submodule F V, u ≤ w ∧ w ≤ a ∧ Module.finrank F w = h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huh
  clear huh
  induction d with
  | zero => exact ⟨u, le_rfl, hua, Nat.add_zero _⟩
  | succ d ih =>
    obtain ⟨w, huw, hwa, hdimw⟩ := ih (Nat.le_of_succ_le hha)
    have hnotle : ¬ a ≤ w := fun haw ↦ by
      have := finrank_mono haw
      omega
    obtain ⟨v, hva, hvw⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    refine ⟨w ⊔ F ∙ v, huw.trans le_sup_left,
      sup_le hwa (span_le.mpr (Set.singleton_subset_iff.mpr hva)), ?_⟩
    rw [finrank_sup_span_singleton hvw, hdimw, add_assoc]

variable [Finite F]

private lemma le_of_grassmannianLe_subset_le {M W : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Module.finrank F M) (hsub : ∀ ⦃H⦄, H ∈ grassmannianLe M k → H ≤ W) : M ≤ W := by
  intro v hvM
  rcases eq_or_ne v 0 with rfl | hv0
  · exact W.zero_mem
  · have hv_le : (F ∙ v) ≤ M := span_le.mpr (Set.singleton_subset_iff.mpr hvM)
    have hv_dim : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv0
    obtain ⟨H, hvH, hHM, hHdim⟩ :=
      exists_le_and_le_and_finrank_eq_of_le hv_le (h := k) (by omega) hkm
    exact hsub (mem_grassmannianLe_iff.mpr ⟨hHM, hHdim⟩) (hvH (mem_span_singleton_self v))

/-- The ambient paper upper shadow `subspaceUpperShadow` coincides with
`Submodule.subspaceCoShadow`. -/
theorem subspaceUpperShadow_eq_subspaceCoShadow (r : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceUpperShadow r ℋ = subspaceCoShadow F V r ℋ := by
  ext T
  simp only [mem_subspaceUpperShadow_iff, mem_subspaceCoShadow_iff, Finset.subset_iff,
    mem_grassmannianLe_iff, and_imp]

/-- For $r \ge 1$, if every member of $\mathcal{H}$ is contained in $W$, then the relative upper
shadow `subspaceUpperShadowOn W r ℋ` coincides with the ambient upper shadow
`subspaceUpperShadow r ℋ`. -/
theorem subspaceUpperShadowOn_eq_subspaceUpperShadow_of_le {W : Submodule F V} {r : ℕ}
    (hr : 1 ≤ r) {ℋ : Finset (Submodule F V)} (hℋW : ∀ ⦃H⦄, H ∈ ℋ → H ≤ W) :
    subspaceUpperShadowOn W r ℋ = subspaceUpperShadow r ℋ := by
  ext U
  simp only [mem_subspaceUpperShadowOn_iff, mem_subspaceUpperShadow_iff]
  refine ⟨fun ⟨_, hdim, hsub⟩ ↦ ⟨hdim, hsub⟩, fun ⟨hdim, hsub⟩ ↦ ⟨?_, hdim, hsub⟩⟩
  exact le_of_grassmannianLe_subset_le hr (by omega) fun H hH ↦ hℋW (hsub hH)

/-- For $r \ge 1$, if every member of $\mathcal{H}$ is contained in $W$, then
`subspaceUpperShadowOn W r ℋ` coincides with `Submodule.subspaceCoShadow F V r ℋ`. -/
theorem subspaceUpperShadowOn_eq_subspaceCoShadow_of_le {W : Submodule F V} {r : ℕ}
    (hr : 1 ≤ r) {ℋ : Finset (Submodule F V)} (hℋW : ∀ ⦃H⦄, H ∈ ℋ → H ≤ W) :
    subspaceUpperShadowOn W r ℋ = subspaceCoShadow F V r ℋ :=
  (subspaceUpperShadowOn_eq_subspaceUpperShadow_of_le hr hℋW).trans
    (subspaceUpperShadow_eq_subspaceCoShadow r ℋ)

/-- The ambient paper lower shadow `subspaceLowerShadow` coincides with
`Submodule.subspaceShadow`. -/
theorem subspaceLowerShadow_eq_subspaceShadow (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceLowerShadow k ℋ = subspaceShadow F V k ℋ := by
  by_cases hk : 1 ≤ k
  · ext G
    simp [hk]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- If every member of $\mathcal{H}$ is contained in $W$, then `subspaceLowerShadowOn W k ℋ`
coincides with `Submodule.subspaceShadow F V k ℋ`. -/
theorem subspaceLowerShadowOn_eq_subspaceShadow_of_le {W : Submodule F V} {k : ℕ}
    {ℋ : Finset (Submodule F V)} (hℋW : ∀ H ∈ ℋ, H ≤ W) :
    subspaceLowerShadowOn W k ℋ = subspaceShadow F V k ℋ :=
  (subspaceLowerShadowOn_eq_subspaceLowerShadow_of_le hℋW).trans
    (subspaceLowerShadow_eq_subspaceShadow k ℋ)

/-- **Chowdhury–Patkós co-shadow theorem, ambient upper bound**: for $k \ge 1$,
$\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, one has
$|\nabla\mathcal{H}| \le \binom{m}{k + 1}_{|F|}$. -/
theorem card_subspaceUpperShadow_le_realQBinom {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannian F V k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceUpperShadow k ℋ).card : ℝ) ≤ realQBinom (Nat.card F) m (k + 1) := by
  rw [subspaceUpperShadow_eq_subspaceCoShadow]
  exact card_subspaceCoShadow_le_realQBinom hk (fun _ hH ↦ mem_grassmannian_iff.mp (hℋ hH)) hm hcard

/-- **Chowdhury–Patkós co-shadow theorem, ambient equality characterization**: for
$k \ge 1$, $\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, equality $|\nabla\mathcal{H}| = \binom{m}{k + 1}_{|F|}$ holds
if and only if $m = m_0 \in \mathbb{N}$ ($m_0 \ge k$) and $\mathcal{H} = \mathrm{grassmannianLe}\ M\
k$ for some $M \in \mathrm{grassmannian}\ F\ V\ m_0$. -/
theorem card_subspaceUpperShadow_eq_realQBinom_iff {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannian F V k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceUpperShadow k ℋ).card : ℝ) = realQBinom (Nat.card F) m (k + 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannian F V m₀ ∧ ℋ = grassmannianLe M k := by
  rw [subspaceUpperShadow_eq_subspaceCoShadow,
    card_subspaceCoShadow_eq_realQBinom_iff hk (fun _ hH ↦ mem_grassmannian_iff.mp (hℋ hH)) hm
      hcard]
  refine ⟨fun ⟨M, m₀, hkm₀, hm₀, hMdim, hiff⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, mem_grassmannian_iff.mpr hMdim, ?_⟩,
    fun ⟨M, m₀, hkm₀, hm₀, hMmem, hEq⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, mem_grassmannian_iff.mp hMmem, ?_⟩⟩
  · ext H
    rw [mem_grassmannianLe_iff, hiff H]
  · intro H
    rw [hEq, mem_grassmannianLe_iff]

/-- **Chowdhury–Patkós co-shadow theorem, relative upper bound inside $W$**: for
$k \ge 1$, $\mathcal{H} \subseteq \mathrm{grassmannianLe}\ W\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, one has
$|\nabla_W\mathcal{H}| \le \binom{m}{k + 1}_{|F|}$. -/
theorem card_subspaceUpperShadowOn_le_realQBinom {W : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannianLe W k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceUpperShadowOn W k ℋ).card : ℝ) ≤ realQBinom (Nat.card F) m (k + 1) := by
  rw [subspaceUpperShadowOn_eq_subspaceUpperShadow_of_le hk
    (fun _ hH ↦ (mem_grassmannianLe_iff.mp (hℋ hH)).1)]
  exact card_subspaceUpperShadow_le_realQBinom hk
    (hℋ.trans (grassmannianLe_subset_grassmannian W k)) hm hcard

/-- **Chowdhury–Patkós co-shadow theorem, relative equality characterization inside $W$**:
for $k \ge 1$, $\mathcal{H} \subseteq \mathrm{grassmannianLe}\ W\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, equality $|\nabla_W\mathcal{H}| = \binom{m}{k + 1}_{|F|}$
holds if and only if $m = m_0 \in \mathbb{N}$ ($m_0 \ge k$) and
$\mathcal{H} = \mathrm{grassmannianLe}\ M\ k$ for some $M \in \mathrm{grassmannianLe}\ W\ m_0$. -/
theorem card_subspaceUpperShadowOn_eq_realQBinom_iff {W : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannianLe W k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceUpperShadowOn W k ℋ).card : ℝ) = realQBinom (Nat.card F) m (k + 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannianLe W m₀ ∧ ℋ = grassmannianLe M k := by
  have hℋW : ∀ ⦃H⦄, H ∈ ℋ → H ≤ W := fun _ hH ↦ (mem_grassmannianLe_iff.mp (hℋ hH)).1
  rw [subspaceUpperShadowOn_eq_subspaceUpperShadow_of_le hk hℋW,
    card_subspaceUpperShadow_eq_realQBinom_iff hk
      (hℋ.trans (grassmannianLe_subset_grassmannian W k)) hm hcard]
  refine ⟨fun ⟨M, m₀, hkm₀, hm₀, hMmem, hEq⟩ ↦ ?_,
    fun ⟨M, m₀, hkm₀, hm₀, hMW, hEq⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, grassmannianLe_subset_grassmannian W m₀ hMW, hEq⟩⟩
  have hMdim : Module.finrank F M = m₀ := mem_grassmannian_iff.mp hMmem
  have hMW : M ≤ W := le_of_grassmannianLe_subset_le hk (hMdim ▸ hkm₀) fun _ hH ↦ hℋW (hEq ▸ hH)
  exact ⟨M, m₀, hkm₀, hm₀, mem_grassmannianLe_iff.mpr ⟨hMW, hMdim⟩, hEq⟩

/-- **Subspace Lovász lower-shadow bound, ambient form**: for $k \ge 1$,
$\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$, and real $m \ge k$ with
$\binom{m}{k}_{|F|} \le |\mathcal{H}|$, one has $\binom{m}{k - 1}_{|F|} \le |\Delta\mathcal{H}|$. -/
theorem realQBinom_le_card_subspaceLowerShadow {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannian F V k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : realQBinom (Nat.card F) m k ≤ (ℋ.card : ℝ)) :
    realQBinom (Nat.card F) m (k - 1) ≤ ((subspaceLowerShadow k ℋ).card : ℝ) := by
  rw [subspaceLowerShadow_eq_subspaceShadow]
  exact realQBinom_le_card_subspaceShadow hk (fun _ hH ↦ mem_grassmannian_iff.mp (hℋ hH)) hm hcard

/-- **Subspace Lovász lower-shadow equality characterization, ambient form**: for $k \ge 2$,
$\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, equality $|\Delta\mathcal{H}| = \binom{m}{k - 1}_{|F|}$ holds
if and only if $m = m_0 \in \mathbb{N}$ ($m_0 \ge k$) and $\mathcal{H} = \mathrm{grassmannianLe}\ M\
k$ for some $M \in \mathrm{grassmannian}\ F\ V\ m_0$. -/
theorem card_subspaceLowerShadow_eq_realQBinom_iff {k : ℕ} (hk : 2 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannian F V k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceLowerShadow k ℋ).card : ℝ) = realQBinom (Nat.card F) m (k - 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannian F V m₀ ∧ ℋ = grassmannianLe M k := by
  rw [subspaceLowerShadow_eq_subspaceShadow,
    card_subspaceShadow_eq_realQBinom_iff hk (fun _ hH ↦ mem_grassmannian_iff.mp (hℋ hH)) hm hcard]
  refine ⟨fun ⟨M, m₀, hkm₀, hm₀, hMdim, hiff⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, mem_grassmannian_iff.mpr hMdim, ?_⟩,
    fun ⟨M, m₀, hkm₀, hm₀, hMmem, hEq⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, mem_grassmannian_iff.mp hMmem, ?_⟩⟩
  · ext H
    rw [mem_grassmannianLe_iff, hiff H]
  · intro H
    rw [hEq, mem_grassmannianLe_iff]

/-- **Subspace Lovász lower-shadow bound, relative form inside $W$**: for $k \ge 1$,
$\mathcal{H} \subseteq \mathrm{grassmannianLe}\ W\ k$, and real $m \ge k$ with
$\binom{m}{k}_{|F|} \le |\mathcal{H}|$, one has
$\binom{m}{k - 1}_{|F|} \le |\Delta_W\mathcal{H}|$. -/
theorem realQBinom_le_card_subspaceLowerShadowOn {W : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannianLe W k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : realQBinom (Nat.card F) m k ≤ (ℋ.card : ℝ)) :
    realQBinom (Nat.card F) m (k - 1) ≤ ((subspaceLowerShadowOn W k ℋ).card : ℝ) := by
  rw [subspaceLowerShadowOn_eq_subspaceLowerShadow_of_le
    (fun _ hH ↦ (mem_grassmannianLe_iff.mp (hℋ hH)).1)]
  exact realQBinom_le_card_subspaceLowerShadow hk
    (hℋ.trans (grassmannianLe_subset_grassmannian W k)) hm hcard

/-- **Subspace Lovász lower-shadow equality characterization, relative form inside $W$**: for
$k \ge 2$, $\mathcal{H} \subseteq \mathrm{grassmannianLe}\ W\ k$, and real $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_{|F|}$, equality $|\Delta_W\mathcal{H}| = \binom{m}{k - 1}_{|F|}$
holds if and only if $m = m_0 \in \mathbb{N}$ ($m_0 \ge k$) and
$\mathcal{H} = \mathrm{grassmannianLe}\ M\ k$ for some $M \in \mathrm{grassmannianLe}\ W\ m_0$. -/
theorem card_subspaceLowerShadowOn_eq_realQBinom_iff {W : Submodule F V} {k : ℕ} (hk : 2 ≤ k)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ grassmannianLe W k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (ℋ.card : ℝ) = realQBinom (Nat.card F) m k) :
    ((subspaceLowerShadowOn W k ℋ).card : ℝ) = realQBinom (Nat.card F) m (k - 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannianLe W m₀ ∧ ℋ = grassmannianLe M k := by
  have hℋW : ∀ H ∈ ℋ, H ≤ W := fun _ hH ↦ (mem_grassmannianLe_iff.mp (hℋ hH)).1
  rw [subspaceLowerShadowOn_eq_subspaceLowerShadow_of_le hℋW,
    card_subspaceLowerShadow_eq_realQBinom_iff hk
      (hℋ.trans (grassmannianLe_subset_grassmannian W k)) hm hcard]
  refine ⟨fun ⟨M, m₀, hkm₀, hm₀, hMmem, hEq⟩ ↦ ?_,
    fun ⟨M, m₀, hkm₀, hm₀, hMW, hEq⟩ ↦
      ⟨M, m₀, hkm₀, hm₀, grassmannianLe_subset_grassmannian W m₀ hMW, hEq⟩⟩
  have hMdim : Module.finrank F M = m₀ := mem_grassmannian_iff.mp hMmem
  have hMW : M ≤ W :=
    le_of_grassmannianLe_subset_le (by omega) (hMdim ▸ hkm₀) fun _ hH ↦ hℋW _ (hEq ▸ hH)
  exact ⟨M, m₀, hkm₀, hm₀, mem_grassmannianLe_iff.mpr ⟨hMW, hMdim⟩, hEq⟩

end ShadowBridgesAndTheorem22

/-! ### 2. Fiber-Closed Projection Decompositions and Repaired Lemma 2.7 -/

section FiberClosedAndLemma27

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- If $E \in \mathrm{grassmannian}\ F\ V\ 1$ and $E \oplus W = V$, then
$W \in \mathrm{grassmannian}\ F\ V\ (\dim_F V - 1)$. -/
theorem mem_grassmannian_sub_one_of_isCompl {E W : Submodule F V}
    (hE : E ∈ grassmannian F V 1) (hEW : IsCompl E W) :
    W ∈ grassmannian F V (Module.finrank F V - 1) := by
  rw [mem_grassmannian_iff]
  have hEdim : Module.finrank F E = 1 := mem_grassmannian_iff.mp hE
  have hmod := finrank_sup_add_finrank_inf_eq E W
  rw [hEW.codisjoint.eq_top, finrank_top F V, hEW.disjoint.eq_bot, finrank_bot, add_zero,
    hEdim] at hmod
  omega

/-- Lower shadow of the full disjoint-subspace family over an ambient subspace $M$ disjoint from
$E$: for $1 \le k \le \dim_F M$ and $E \sqcap M = \bot$,
$\Delta(\mathrm{disjointSubspaces}\ (M \sqcup E)\ E\ k) =
\mathrm{disjointSubspaces}\ (M \sqcup E)\ E\ (k - 1)$. -/
theorem subspaceLowerShadow_disjointSubspaces_sup_of_le {E M : Submodule F V} {k : ℕ}
    (hk : 1 ≤ k) (hkM : k ≤ Module.finrank F M) (hEM : Disjoint E M) :
    subspaceLowerShadow k (disjointSubspaces (M ⊔ E) E k) =
      disjointSubspaces (M ⊔ E) E (k - 1) := by
  classical
  rw [disjointSubspaces_eq_biUnion hEM k, subspaceLowerShadow_biUnion,
    disjointSubspaces_eq_biUnion hEM (k - 1)]
  ext A
  simp only [Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, hA⟩
    rcases mem_grassmannianLe_iff.mp hB with ⟨hBM, hBdim⟩
    have hEB : Disjoint E B := hEM.mono_right hBM
    rw [subspaceLowerShadow_disjointSubspaces_sup hk hEB hBdim,
      disjointSubspaces_eq_biUnion hEB (k - 1), Finset.mem_biUnion] at hA
    obtain ⟨G, hGB, hAG⟩ := hA
    exact ⟨G, grassmannianLe_mono hBM (k - 1) hGB, hAG⟩
  · rintro ⟨G, hGM, hAG⟩
    rcases mem_grassmannianLe_iff.mp hGM with ⟨hG_le_M, hGdim⟩
    obtain ⟨B, hGB, hBM, hBdim⟩ :=
      exists_le_and_le_and_finrank_eq_of_le hG_le_M (h := k) (by omega) hkM
    have hEB : Disjoint E B := hEM.mono_right hBM
    refine ⟨B, mem_grassmannianLe_iff.mpr ⟨hBM, hBdim⟩, ?_⟩
    rw [subspaceLowerShadow_disjointSubspaces_sup hk hEB hBdim]
    rcases mem_disjointSubspaces_iff.mp hAG with ⟨hAGE, hEA, hAdim⟩
    exact mem_disjointSubspaces_iff.mpr ⟨hAGE.trans (sup_le_sup_right hGB E), hEA, hAdim⟩

/-- Projection-fiber decomposition of a fiber-closed family: if $E \sqcap W = \bot$,
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ (W \sqcup E)\ E\ k$, and every $A \in
\mathcal{H}$ satisfies $\mathrm{disjointSubspaces}\ (A \sqcup E)\ E\ k \subseteq \mathcal{H}$, then
$\mathcal{B} = \mathcal{H}.\mathrm{image}\ (\mathrm{projAlong}\ E\ W)$ lies in
`grassmannianLe W k` and $\mathcal{H} = \biguplus_{B \in \mathcal{B}} \mathrm{disjointSubspaces}\
(B \sqcup E)\ E\ k$. -/
theorem eq_biUnion_projAlong_of_disjoint_closed [DecidableEq (Submodule F V)]
    {E W : Submodule F V} {k : ℕ} (hEW : Disjoint E W)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ disjointSubspaces (W ⊔ E) E k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    ℋ.image (projAlong E W) ⊆ grassmannianLe W k ∧
      ℋ = (ℋ.image (projAlong E W)).biUnion (fun B ↦ disjointSubspaces (B ⊔ E) E k) := by
  have hℬ : ℋ.image (projAlong E W) ⊆ grassmannianLe W k := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact projAlong_mem_grassmannianLe hEW (hℋ hA)
  refine ⟨hℬ, ?_⟩
  ext A
  simp only [Finset.mem_biUnion, Finset.mem_image]
  refine ⟨fun hA ↦ ⟨projAlong E W A, ⟨A, hA, rfl⟩, ?_⟩, ?_⟩
  · exact (projAlong_eq_iff_mem_disjointSubspaces hEW
      (projAlong_mem_grassmannianLe hEW (hℋ hA)) (hℋ hA)).mp rfl
  · rintro ⟨B, ⟨A₀, hA₀, rfl⟩, hAB⟩
    have hBmem : projAlong E W A₀ ∈ grassmannianLe W k :=
      projAlong_mem_grassmannianLe hEW (hℋ hA₀)
    rcases mem_grassmannianLe_iff.mp hBmem with ⟨hBW, hBdim⟩
    have hA₀B : A₀ ∈ disjointSubspaces (projAlong E W A₀ ⊔ E) E k :=
      (projAlong_eq_iff_mem_disjointSubspaces hEW hBmem (hℋ hA₀)).mp rfl
    have hsup := disjointSubspaces_sup_eq (hEW.mono_right hBW) hBdim hA₀B
    exact hfib hA₀ (hsup.symm ▸ hAB)

/-- Exact fiber-projection cardinality identity for a fiber-closed family
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ (W \sqcup E)\ E\ k$:
$|\mathcal{H}| = |F|^{k \dim_F E} \cdot
|\mathcal{H}.\mathrm{image}\ (\mathrm{projAlong}\ E\ W)|$. -/
theorem card_eq_pow_mul_card_image_projAlong [DecidableEq (Submodule F V)]
    {E W : Submodule F V} {k : ℕ} (hEW : Disjoint E W)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ disjointSubspaces (W ⊔ E) E k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    ℋ.card = (Nat.card F) ^ (k * Module.finrank F E) * (ℋ.image (projAlong E W)).card := by
  obtain ⟨hℬ, hEq⟩ := eq_biUnion_projAlong_of_disjoint_closed hEW hℋ hfib
  let ℬ := ℋ.image (projAlong E W)
  have hdisj : (ℬ : Set (Submodule F V)).PairwiseDisjoint
      (fun B ↦ disjointSubspaces (B ⊔ E) E k) :=
    fun B₁ h₁ B₂ h₂ hne ↦ disjoint_disjointSubspaces_of_ne hEW (hℬ h₁) (hℬ h₂) hne
  conv_lhs => rw [hEq]
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ B ∈ ℬ,
      (disjointSubspaces (B ⊔ E) E k).card = (Nat.card F) ^ (k * Module.finrank F E) := by
    intro B hB
    rcases mem_grassmannianLe_iff.mp (hℬ hB) with ⟨hBW, hBdim⟩
    exact card_disjointSubspaces_sup (hEW.mono_right hBW) hBdim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Lower-shadow fiber decomposition for a fiber-closed family: when $1 \le k$, $E \sqcap W = \bot$,
and $\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ (W \sqcup E)\ E\ k$ is fiber-closed with
projection $\mathcal{B} = \mathcal{H}.\mathrm{image}\ (\mathrm{projAlong}\ E\ W)$, the lower shadow
$\Delta\mathcal{H}$ decomposes as the union of $(k - 1)$-fibers over $\Delta_W\mathcal{B}$. -/
theorem subspaceLowerShadow_eq_biUnion_of_disjoint_closed [DecidableEq (Submodule F V)]
    {E W : Submodule F V} {k : ℕ} (hk : 1 ≤ k) (hEW : Disjoint E W)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ disjointSubspaces (W ⊔ E) E k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    subspaceLowerShadow k ℋ =
      (subspaceLowerShadowOn W k (ℋ.image (projAlong E W))).biUnion
        (fun G ↦ disjointSubspaces (G ⊔ E) E (k - 1)) := by
  obtain ⟨hℬ, hEq⟩ := eq_biUnion_projAlong_of_disjoint_closed hEW hℋ hfib
  let ℬ := ℋ.image (projAlong E W)
  conv_lhs => rw [hEq]
  rw [subspaceLowerShadow_biUnion]
  ext A
  simp only [Finset.mem_biUnion, mem_subspaceLowerShadowOn_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, hA⟩
    rcases mem_grassmannianLe_iff.mp (hℬ hB) with ⟨hBW, hBdim⟩
    have hEB : Disjoint E B := hEW.mono_right hBW
    rw [subspaceLowerShadow_disjointSubspaces_sup hk hEB hBdim,
      disjointSubspaces_eq_biUnion hEB (k - 1), Finset.mem_biUnion] at hA
    obtain ⟨G, hGB, hAG⟩ := hA
    rcases mem_grassmannianLe_iff.mp hGB with ⟨hG_le_B, hGdim⟩
    exact ⟨G, ⟨hk, hG_le_B.trans hBW, hGdim, B, hB, hG_le_B⟩, hAG⟩
  · rintro ⟨G, ⟨-, _, hGdim, B, hB, hGB⟩, hAG⟩
    rcases mem_grassmannianLe_iff.mp (hℬ hB) with ⟨hBW, hBdim⟩
    have hEB : Disjoint E B := hEW.mono_right hBW
    refine ⟨B, hB, ?_⟩
    rw [subspaceLowerShadow_disjointSubspaces_sup hk hEB hBdim]
    rcases mem_disjointSubspaces_iff.mp hAG with ⟨hAGE, hEA, hAdim⟩
    exact mem_disjointSubspaces_iff.mpr ⟨hAGE.trans (sup_le_sup_right hGB E), hEA, hAdim⟩

/-- Exact lower-shadow cardinality identity for a fiber-closed family: for $1 \le k$,
$E \sqcap W = \bot$, and fiber-closed $\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ (W \sqcup
E)\ E\ k$ with projection $\mathcal{B} = \mathcal{H}.\mathrm{image}\ (\mathrm{projAlong}\ E\ W)$,
$|\Delta\mathcal{H}| = |F|^{(k - 1) \dim_F E} \cdot |\Delta_W\mathcal{B}|$. -/
theorem card_subspaceLowerShadow_eq_pow_mul_of_disjoint_closed [DecidableEq (Submodule F V)]
    {E W : Submodule F V} {k : ℕ} (hk : 1 ≤ k) (hEW : Disjoint E W)
    {ℋ : Finset (Submodule F V)} (hℋ : ℋ ⊆ disjointSubspaces (W ⊔ E) E k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    (subspaceLowerShadow k ℋ).card =
      (Nat.card F) ^ ((k - 1) * Module.finrank F E) *
        (subspaceLowerShadowOn W k (ℋ.image (projAlong E W))).card := by
  rw [subspaceLowerShadow_eq_biUnion_of_disjoint_closed hk hEW hℋ hfib]
  let 𝒟 := subspaceLowerShadowOn W k (ℋ.image (projAlong E W))
  have h𝒟 : 𝒟 ⊆ grassmannianLe W (k - 1) := by
    intro G hG
    rcases mem_subspaceLowerShadowOn_iff.mp hG with ⟨-, hGW, hGdim, -⟩
    exact mem_grassmannianLe_iff.mpr ⟨hGW, hGdim⟩
  have hdisj : (𝒟 : Set (Submodule F V)).PairwiseDisjoint
      (fun G ↦ disjointSubspaces (G ⊔ E) E (k - 1)) :=
    fun G₁ h₁ G₂ h₂ hne ↦ disjoint_disjointSubspaces_of_ne hEW (h𝒟 h₁) (h𝒟 h₂) hne
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ G ∈ 𝒟,
      (disjointSubspaces (G ⊔ E) E (k - 1)).card =
        (Nat.card F) ^ ((k - 1) * Module.finrank F E) := by
    intro G hG
    rcases mem_grassmannianLe_iff.mp (h𝒟 hG) with ⟨hGW, hGdim⟩
    exact card_disjointSubspaces_sup (hEW.mono_right hGW) hGdim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Fiber-closed disjoint-subspace lower-shadow inequality**: let $\dim_F E = 1$ and
$E \oplus W = V$, let $k \ge 1$ and real $m \ge k$, and let
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ k$ be a fiber-closed family with
$|\mathcal{H}| = q^k \binom{m}{k}_q$ (or more generally $|\mathcal{H}| \ge q^k \binom{m}{k}_q$),
where $q = |F|$. Then $|\Delta\mathcal{H}| \ge q^{k - 1} \binom{m}{k - 1}_q$. -/
theorem pow_mul_realQBinom_le_card_subspaceLowerShadow_of_le_of_disjoint_closed
    {E W : Submodule F V} (hEdim : Module.finrank F E = 1) (hEW : IsCompl E W)
    {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Submodule F V)}
    (hℋ : ℋ ⊆ disjointSubspaces (⊤ : Submodule F V) E k) {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (Nat.card F : ℝ) ^ k * realQBinom (Nat.card F) m k ≤ (ℋ.card : ℝ))
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    (Nat.card F : ℝ) ^ (k - 1) * realQBinom (Nat.card F) m (k - 1) ≤
      ((subspaceLowerShadow k ℋ).card : ℝ) := by
  classical
  have htop : W ⊔ E = ⊤ := sup_comm E W ▸ hEW.codisjoint.eq_top
  have hℋ' : ℋ ⊆ disjointSubspaces (W ⊔ E) E k := htop.symm ▸ hℋ
  obtain ⟨hℬ, -⟩ := eq_biUnion_projAlong_of_disjoint_closed hEW.disjoint hℋ' hfib
  have hcard_ℋ := card_eq_pow_mul_card_image_projAlong hEW.disjoint hℋ' hfib
  have hcard_Δ := card_subspaceLowerShadow_eq_pow_mul_of_disjoint_closed hk hEW.disjoint hℋ' hfib
  rw [hEdim, mul_one] at hcard_ℋ hcard_Δ
  let q : ℝ := Nat.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (Finite.one_lt_card (α := F)))
  have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
  have hcard_ℬ : realQBinom q m k ≤ ((ℋ.image (projAlong E W)).card : ℝ) := by
    have hmul : q ^ k * realQBinom q m k ≤ q ^ k * ((ℋ.image (projAlong E W)).card : ℝ) := by
      calc q ^ k * realQBinom q m k
          ≤ (ℋ.card : ℝ) := hcard
        _ = q ^ k * ((ℋ.image (projAlong E W)).card : ℝ) := by
            rw [hcard_ℋ, Nat.cast_mul, Nat.cast_pow]
    exact le_of_mul_le_mul_left hmul hqk_pos
  have hshad_le := realQBinom_le_card_subspaceLowerShadowOn hk hℬ hm hcard_ℬ
  rw [hcard_Δ, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left hshad_le (pow_nonneg hq_pos.le (k - 1))

/-- **Fiber-closed lower-shadow bound (equality cardinality hypothesis)**: for
$\dim_F E = 1$, $E \oplus W = V$, $k \ge 1$, real $m \ge k$, and fiber-closed
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ k$ satisfying
$|\mathcal{H}| = q^k \binom{m}{k}_q$ ($q = |F|$), one has
$q^{k - 1} \binom{m}{k - 1}_q \le |\Delta\mathcal{H}|$. -/
theorem pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed
    {E W : Submodule F V} (hEdim : Module.finrank F E = 1) (hEW : IsCompl E W)
    {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Submodule F V)}
    (hℋ : ℋ ⊆ disjointSubspaces (⊤ : Submodule F V) E k) {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (ℋ.card : ℝ) = (Nat.card F : ℝ) ^ k * realQBinom (Nat.card F) m k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    (Nat.card F : ℝ) ^ (k - 1) * realQBinom (Nat.card F) m (k - 1) ≤
      ((subspaceLowerShadow k ℋ).card : ℝ) :=
  pow_mul_realQBinom_le_card_subspaceLowerShadow_of_le_of_disjoint_closed hEdim hEW hk hℋ hm
    hcard.symm.le hfib

/-- Complement-free specialization of the fiber-closed lower-shadow bound: for any line
$E \in \mathrm{grassmannian}\ F\ V\ 1$, $k \ge 1$, real $m \ge k$, and fiber-closed
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ k$ with
$|\mathcal{H}| = q^k \binom{m}{k}_q$, one has
$q^{k - 1} \binom{m}{k - 1}_q \le |\Delta\mathcal{H}|$. -/
theorem pow_mul_realQBinom_le_card_subspaceLowerShadow_of_mem_grassmannian_one
    {E : Submodule F V} (hE : E ∈ grassmannian F V 1)
    {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Submodule F V)}
    (hℋ : ℋ ⊆ disjointSubspaces (⊤ : Submodule F V) E k) {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (ℋ.card : ℝ) = (Nat.card F : ℝ) ^ k * realQBinom (Nat.card F) m k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    (Nat.card F : ℝ) ^ (k - 1) * realQBinom (Nat.card F) m (k - 1) ≤
      ((subspaceLowerShadow k ℋ).card : ℝ) := by
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  exact pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed
    (mem_grassmannian_iff.mp hE) hEW hk hℋ hm hcard hfib

/-- **Fiber-closed lower-shadow equality characterization (`biUnion` form)**: let
$\dim_F E = 1$ and $E \oplus W = V$, let $k \ge 2$ and real $m \ge k$, and let
$\mathcal{H} \subseteq \mathrm{disjointSubspaces}\ \top\ E\ k$ be fiber-closed with
$|\mathcal{H}| = q^k \binom{m}{k}_q$ ($q = |F|$). Then
$|\Delta\mathcal{H}| = q^{k - 1} \binom{m}{k - 1}_q$ holds if and only if there exist
$M \in \mathrm{grassmannianLe}\ W\ m_0$ and $m_0 \in \mathbb{N}$ with $k \le m_0$ and $m_0 = m$
such that $\mathcal{H} = \biguplus_{B \in \mathrm{grassmannianLe}\ M\ k}
\mathrm{disjointSubspaces}\ (B \sqcup E)\ E\ k$. -/
theorem card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed
    [DecidableEq (Submodule F V)] {E W : Submodule F V}
    (hEdim : Module.finrank F E = 1) (hEW : IsCompl E W)
    {k : ℕ} (hk : 2 ≤ k) {ℋ : Finset (Submodule F V)}
    (hℋ : ℋ ⊆ disjointSubspaces (⊤ : Submodule F V) E k) {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (ℋ.card : ℝ) = (Nat.card F : ℝ) ^ k * realQBinom (Nat.card F) m k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    ((subspaceLowerShadow k ℋ).card : ℝ) =
        (Nat.card F : ℝ) ^ (k - 1) * realQBinom (Nat.card F) m (k - 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannianLe W m₀ ∧
          ℋ = (grassmannianLe M k).biUnion (fun B ↦ disjointSubspaces (B ⊔ E) E k) := by
  have hk1 : 1 ≤ k := by omega
  have htop : W ⊔ E = ⊤ := sup_comm E W ▸ hEW.codisjoint.eq_top
  have hℋ' : ℋ ⊆ disjointSubspaces (W ⊔ E) E k := htop.symm ▸ hℋ
  obtain ⟨hℬ, hℋ_biUnion⟩ := eq_biUnion_projAlong_of_disjoint_closed hEW.disjoint hℋ' hfib
  have hcard_ℋ := card_eq_pow_mul_card_image_projAlong hEW.disjoint hℋ' hfib
  have hcard_Δ := card_subspaceLowerShadow_eq_pow_mul_of_disjoint_closed hk1 hEW.disjoint hℋ' hfib
  rw [hEdim, mul_one] at hcard_ℋ hcard_Δ
  let q_nat : ℕ := Nat.card F
  have hq2 : 2 ≤ q_nat := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (q_nat : ℝ) := by exact_mod_cast (by omega : 0 < q_nat)
  let ℬ := ℋ.image (projAlong E W)
  have hcard_ℬ : (ℬ.card : ℝ) = realQBinom (q_nat : ℝ) m k := by
    apply mul_left_cancel₀ (pow_pos hq_pos k).ne'
    calc (q_nat : ℝ) ^ k * (ℬ.card : ℝ)
        = (ℋ.card : ℝ) := by rw [hcard_ℋ, Nat.cast_mul, Nat.cast_pow]
      _ = (q_nat : ℝ) ^ k * realQBinom (q_nat : ℝ) m k := hcard
  refine ⟨fun hEq_Δ ↦ ?_, ?_⟩
  · have hshad_eq : ((subspaceLowerShadowOn W k ℬ).card : ℝ) =
        realQBinom (q_nat : ℝ) m (k - 1) := by
      apply mul_left_cancel₀ (pow_pos hq_pos (k - 1)).ne'
      calc (q_nat : ℝ) ^ (k - 1) * ((subspaceLowerShadowOn W k ℬ).card : ℝ)
          = ((subspaceLowerShadow k ℋ).card : ℝ) := by rw [hcard_Δ, Nat.cast_mul, Nat.cast_pow]
        _ = (q_nat : ℝ) ^ (k - 1) * realQBinom (q_nat : ℝ) m (k - 1) := hEq_Δ
    obtain ⟨M, m₀, hkm₀, hm₀, hMW, hℬ_eq⟩ :=
      (card_subspaceLowerShadowOn_eq_realQBinom_iff hk hℬ hm hcard_ℬ).mp hshad_eq
    refine ⟨M, m₀, hkm₀, hm₀, hMW, ?_⟩
    exact hℋ_biUnion.trans (by rw [hℬ_eq])
  · rintro ⟨M, m₀, hkm₀, rfl, hMW, hEq_ℋ⟩
    rcases mem_grassmannianLe_iff.mp hMW with ⟨hM_le_W, hMdim⟩
    have hEM : Disjoint E M := hEW.disjoint.mono_right hM_le_W
    rw [← disjointSubspaces_eq_biUnion hEM k] at hEq_ℋ
    rw [hEq_ℋ, subspaceLowerShadow_disjointSubspaces_sup_of_le hk1 (hMdim ▸ hkm₀) hEM,
      card_disjointSubspaces le_sup_right (k - 1)]
    have hMEdim := finrank_sup_add_finrank_inf_eq M E
    rw [hEM.symm.eq_bot, finrank_bot, add_zero, hMdim, hEdim] at hMEdim
    have hsub : Module.finrank F ↥(M ⊔ E) - Module.finrank F E = m₀ := by omega
    rw [hsub, hEdim, mul_one, Nat.cast_mul, Nat.cast_pow, realQBinom_natCast_both hq2]

/-- **Fiber-closed lower-shadow equality characterization (`DecidableEq`-free form)**: under
the same hypotheses as
`card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed`,
equality $|\Delta\mathcal{H}| = q^{k - 1} \binom{m}{k - 1}_q$ holds if and only if there exist
$M \in \mathrm{grassmannianLe}\ W\ m_0$ and $m_0 \in \mathbb{N}$ with $k \le m_0$ and $m_0 = m$
such that $\mathcal{H} = \mathrm{disjointSubspaces}\ (M \sqcup E)\ E\ k$. -/
theorem card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_eq_disjointSubspaces
    {E W : Submodule F V} (hEdim : Module.finrank F E = 1) (hEW : IsCompl E W)
    {k : ℕ} (hk : 2 ≤ k) {ℋ : Finset (Submodule F V)}
    (hℋ : ℋ ⊆ disjointSubspaces (⊤ : Submodule F V) E k) {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (ℋ.card : ℝ) = (Nat.card F : ℝ) ^ k * realQBinom (Nat.card F) m k)
    (hfib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E k ⊆ ℋ) :
    ((subspaceLowerShadow k ℋ).card : ℝ) =
        (Nat.card F : ℝ) ^ (k - 1) * realQBinom (Nat.card F) m (k - 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ M ∈ grassmannianLe W m₀ ∧
          ℋ = disjointSubspaces (M ⊔ E) E k := by
  classical
  rw [card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed hEdim hEW hk hℋ hm
    hcard hfib]
  refine ⟨fun ⟨M, m₀, hkm₀, hm₀, hMW, hEq⟩ ↦ ⟨M, m₀, hkm₀, hm₀, hMW, ?_⟩,
    fun ⟨M, m₀, hkm₀, hm₀, hMW, hEq⟩ ↦ ⟨M, m₀, hkm₀, hm₀, hMW, ?_⟩⟩
  · exact hEq.trans
      (disjointSubspaces_eq_biUnion (hEW.disjoint.mono_right (mem_grassmannianLe_iff.mp hMW).1)
        k).symm
  · exact hEq.trans
      (disjointSubspaces_eq_biUnion (hEW.disjoint.mono_right (mem_grassmannianLe_iff.mp hMW).1) k)

end FiberClosedAndLemma27

/-! ### 3. Concrete Attainment and Non-Tautology Witness on `Fin 4 → ZMod 2` -/

section FiberShadowWitness

/-- Concrete attainment and non-tautology witness on $(\mathbb{Z}/2\mathbb{Z})^4$ ($q = 2, n = 4,
k = 2, m = 2$) for the fiber-closed lower-shadow bound: choosing $E = \langle e_0 \rangle$,
complementary hyperplane $W = \ker(\mathrm{proj}_0)$ ($\dim W = 3$), and a $2$-dimensional plane
$M \le W$, the fiber-closed family $\mathcal{H} = \mathrm{disjointSubspaces}\ (M \sqcup E)\ E\ 2$
satisfies $|\mathcal{H}| = 4 = 2^2 \binom{2}{2}_2$, attains
$|\Delta\mathcal{H}| = 6 = 2^1 \binom{2}{1}_2$, and is a strict subfamily of
$\mathrm{disjointSubspaces}\ \top\ E\ 2$ (which has size $28$). -/
theorem exists_fiberShadow_attainment_zmod_two_fin_four :
    ∃ (E W M : Submodule (ZMod 2) (Fin 4 → ZMod 2))
      (ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2))),
      E ∈ grassmannian (ZMod 2) (Fin 4 → ZMod 2) 1 ∧
      W ∈ grassmannian (ZMod 2) (Fin 4 → ZMod 2) 3 ∧
      IsCompl E W ∧
      M ∈ grassmannianLe W 2 ∧
      ℋ = disjointSubspaces (M ⊔ E) E 2 ∧
      ℋ ⊂ disjointSubspaces ⊤ E 2 ∧
      (∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E 2 ⊆ ℋ) ∧
      ℋ.card = 4 ∧
      (ℋ.card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ 2 * realQBinom (Nat.card (ZMod 2)) 2 2 ∧
      (subspaceLowerShadow 2 ℋ).card = 6 ∧
      ((subspaceLowerShadow 2 ℋ).card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ (2 - 1) * realQBinom (Nat.card (ZMod 2)) 2 (2 - 1) := by
  let e : Fin 4 → (Fin 4 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 4)
  let E : Submodule (ZMod 2) (Fin 4 → ZMod 2) := span (ZMod 2) {e 0}
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker (LinearMap.proj (0 : Fin 4))
  have hVdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  have hEdim : Module.finrank (ZMod 2) E = 1 :=
    finrank_span_singleton (by intro h; have h0 := congrFun h 0; simp [e, Pi.basisFun_apply] at h0)
  have hE_mem : E ∈ grassmannian (ZMod 2) (Fin 4 → ZMod 2) 1 := mem_grassmannian_iff.mpr hEdim
  have hEW_disj : Disjoint E W := by
    rw [disjoint_iff_inf_le]; intro v ⟨hvE, hvW⟩
    rcases mem_span_singleton.mp hvE with ⟨a, rfl⟩
    have ha0 : a = 0 := by simpa [W, e, Pi.basisFun_apply] using hvW
    subst ha0; simp
  have hWdim : Module.finrank (ZMod 2) W = 3 := by
    have hsurj : Function.Surjective
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 0) := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 0)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top (ZMod 2) (ZMod 2), Module.finrank_self,
      hVdim] at hrn
    dsimp only [W]; omega
  have hEW_top : E ⊔ W = ⊤ := eq_top_of_finrank_eq <| by
    have hm := finrank_sup_add_finrank_inf_eq E W
    rw [hEW_disj.eq_bot, finrank_bot, add_zero, hEdim, hWdim] at hm; omega
  have hEW : IsCompl E W := IsCompl.of_eq hEW_disj.eq_bot hEW_top
  have hW_mem : W ∈ grassmannian (ZMod 2) (Fin 4 → ZMod 2) 3 := mem_grassmannian_iff.mpr hWdim
  obtain ⟨M, hMW⟩ := grassmannianLe_nonempty (W := W) (k := 2) (by omega)
  rcases mem_grassmannianLe_iff.mp hMW with ⟨hM_le_W, hMdim⟩
  have hEM : Disjoint E M := hEW_disj.mono_right hM_le_W
  let ℋ := disjointSubspaces (M ⊔ E) E 2
  have hℋ_sub : ℋ ⊆ disjointSubspaces ⊤ E 2 := fun A hA ↦ by
    rcases mem_disjointSubspaces_iff.mp hA with ⟨_, hEA, hAdim⟩
    exact mem_disjointSubspaces_iff.mpr ⟨le_top, hEA, hAdim⟩
  have hℋ_fib : ∀ ⦃A⦄, A ∈ ℋ → disjointSubspaces (A ⊔ E) E 2 ⊆ ℋ := by
    intro A hA
    rw [disjointSubspaces_sup_eq hEM hMdim hA]
  have hcard4 : ℋ.card = 4 := by
    rw [card_disjointSubspaces_sup hEM hMdim, Nat.card_zmod 2, hEdim]; rfl
  have htop_card : (disjointSubspaces (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) E 2).card = 28 := by
    rw [card_disjointSubspaces_top, hVdim, hEdim, Nat.card_zmod 2]
    change 4 * qBinom 2 3 2 = 28
    rw [qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3), qBinom_two_three_one]
  have hℋ_ssub : ℋ ⊂ disjointSubspaces ⊤ E 2 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hℋ_sub, fun hEq ↦ by
      have hc := congrArg Finset.card hEq
      omega⟩
  have hcard_real :
      (ℋ.card : ℝ) = (Nat.card (ZMod 2) : ℝ) ^ 2 * realQBinom (Nat.card (ZMod 2)) 2 2 := by
    have h22 : realQBinom (2 : ℝ) 2 2 = 1 := by
      simpa using realQBinom_self (by norm_num : (1 : ℝ) < 2) 2
    rw [hcard4, Nat.card_zmod 2, Nat.cast_ofNat, Nat.cast_ofNat, h22]
    norm_num
  have hshad_real :
      ((subspaceLowerShadow 2 ℋ).card : ℝ) =
        (Nat.card (ZMod 2) : ℝ) ^ (2 - 1) * realQBinom (Nat.card (ZMod 2)) 2 (2 - 1) :=
    (card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_eq_disjointSubspaces hEdim hEW le_rfl
      hℋ_sub le_rfl hcard_real hℋ_fib).mpr ⟨M, 2, le_rfl, Nat.cast_two, hMW, rfl⟩
  have hshad_card6 : (subspaceLowerShadow 2 ℋ).card = 6 := by
    have hrhs : (Nat.card (ZMod 2) : ℝ) ^ (2 - 1) * realQBinom (Nat.card (ZMod 2)) 2 (2 - 1) =
        ((6 : ℕ) : ℝ) := by
      rw [Nat.card_zmod 2, Nat.cast_ofNat, realQBinom_one_right]
      norm_num
    exact_mod_cast hshad_real.trans hrhs
  exact ⟨E, W, M, ℋ, hE_mem, hW_mem, hEW, hMW, rfl, hℋ_ssub, hℋ_fib, hcard4, hcard_real,
    hshad_card6, hshad_real⟩

end FiberShadowWitness

end Papers.arxiv_2407_20614
