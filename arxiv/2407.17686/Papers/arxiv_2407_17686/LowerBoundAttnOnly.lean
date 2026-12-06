module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2407_17686.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Conditional Size Lower Bounds on Attention-Only Transformers

This module formalizes the conditional depth-width lower bounds on attention-only causal
transformers representing $k$-th order induction heads under position-only lower-layer attention
(`Section 6.2` and `Appendix E` of `arXiv:2407.17686v1`), proved under standard Lean axioms:

1. **Boolean hypercube $\mathcal{H}_k = \{\pm 1\}^k$ and convex-hull vertex analysis**:
   definitions `signCube`, `boolToSign`, `signCubeFinset`, `signVec`, and `flipSignCoord`, together
   with both the zero-coordinate counterexample `claim_zero_coord_counterexample` and the sharp
   non-zero-coordinate convex-hull non-extremality theorem
   `claim_sign_mem_convexHull_not_extremePoints`.
2. **Low-rank bilinear-quadratic impossibility (`quadScoreForm`, `lemma_lowrank_exists`,
   `lemma_lowrank`)**: unconditional proof that whenever $\mathrm{rank}(M^\times) + 2 \le k$, the
   score form $f(x, y) = x^T M^\times y + y^T \overline{M}^\times y + (m^\times)^T x +
   (\overline{m}^\times)^T y + c^\times$ on $\{\pm 1\}^k \times \{\pm 1\}^k$ cannot have $x = y$ as
   its unique maximizer in $x \in \{\pm 1\}^k$ for every $y \in \{\pm 1\}^k$.
3. **Inductive rank factorization and lower bounds (`hiddenAt_binSeq_factorization`,
   `theorem_lb_general`, `theorem_lb_Llayer_pow`, `theorem_lb_Llayer`, `theorem_lb_kheads`)**:
   inductive bound $\prod_{\ell < m} (H_\ell + 1)$ on the sequence-dependent rank of hidden states
   under `SatisfiesPosOnlyAttn`, ruling out both `RealizesInductionHeadQuery` and
   `RealizesInductionHeadGlobal` whenever $\prod_{\ell=0}^{L-2} (H_\ell + 1) + 2 \le k$.
4. **Joint intended-domain satisfiability (`exists_posOnlyAttn_realizesInductionHeadQuery`)**:
   explicit finite-temperature $2$-layer attention-only transformer with $H_0 = 2$ heads in layer
   $0$ jointly satisfying `SatisfiesPosOnlyAttn` and `RealizesInductionHeadQuery` at $k = 2$,
   $S = 2$, $T = 5$ (immediately above the $H_0 + 3 \le k$ impossibility threshold).

## Main declarations

- `Papers.arxiv_2407_17686.signCube`, `Papers.arxiv_2407_17686.signCubeFinset`,
  `Papers.arxiv_2407_17686.boolToSign`, `Papers.arxiv_2407_17686.signVec`,
  `Papers.arxiv_2407_17686.flipSignCoord`.
- `Papers.arxiv_2407_17686.claim_zero_coord_counterexample`,
  `Papers.arxiv_2407_17686.claim_sign_mem_convexHull_not_extremePoints`.
- `Papers.arxiv_2407_17686.quadScoreForm`, `Papers.arxiv_2407_17686.lemma_lowrank_exists`,
  `Papers.arxiv_2407_17686.lemma_lowrank`.
- `Papers.arxiv_2407_17686.binSeq`, `Papers.arxiv_2407_17686.hiddenAt_binSeq_factorization`.
- `Papers.arxiv_2407_17686.theorem_lb_general`,
  `Papers.arxiv_2407_17686.theorem_lb_Llayer_pow`,
  `Papers.arxiv_2407_17686.theorem_lb_Llayer`,
  `Papers.arxiv_2407_17686.theorem_lb_kheads`.
- `Papers.arxiv_2407_17686.exists_posOnlyAttn_realizesInductionHeadQuery`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `appendix.tex:798-806`: `quadScoreForm`,
  `lemma_lowrank_exists`, `lemma_lowrank`.
- `appendix.tex:822-834` (Case II convex-hull claim): `claim_zero_coord_counterexample`,
  `claim_sign_mem_convexHull_not_extremePoints`.
- `appendix.tex:859-967`:
  `hiddenAt_binSeq_factorization`.
- `constant-depth.tex:251-253`: `theorem_lb_Llayer_pow`,
  `theorem_lb_Llayer`.
- `constant-depth.tex:257-259`: `theorem_lb_kheads`.
- `constant-depth.tex:265-267`: `theorem_lb_general`.

## Formalization Notes

In `appendix.tex:822-834` (`arXiv:2407.17686v1`), Case II of the proof of Lemma E.1 scales a
nonzero nullspace vector $n$ by its smallest-magnitude nonzero entry $n_1$ so that $w = n_1^{-1} n$
has no nonzero entries in $(-1, 1)$ and at least one entry of magnitude $> 1$, and asserts in the
unnumbered Claim (`appendix.tex:832-834`) that $\widetilde{n} = \mathrm{sign}(w) \in \{\pm 1\}^k$
is not a vertex (extreme point) of $\mathrm{conv}(\{\pm 1\}^k \cup \{w\})$. When $w$ has zero
coordinates, this auxiliary geometric claim fails: `claim_zero_coord_counterexample` exhibits an
explicit rank-$2$ matrix on $\mathbb{R}^4$ ($2 \le 4 - 2$) and kernel vector $w = (2, 1, 0, 0)$ for
which every sign completion $\widetilde{n} \in \{\pm 1\}^4$ agreeing with $w$ on its nonzero
entries is an extreme point of $\mathrm{conv}(\{\pm 1\}^4 \cup \{w\})$. The claim holds sharply
whenever $w$ has no zero coordinates (`claim_sign_mem_convexHull_not_extremePoints`), and Lemma E.1
itself (`lemma_lowrank`) holds unconditionally without any non-zero-coordinate restriction via
$\ell_\infty$-normalization and product-measure convex decomposition on $\{\pm 1\}^k$.
-/

public section

namespace Papers.arxiv_2407_17686

open scoped Matrix

/-! ### Boolean Hypercube $\mathcal{H}_k = \{\pm 1\}^k$ and Convex-Hull Vertex Analysis -/

/-- The Boolean sign hypercube $\mathcal{H}_k = \{\pm 1\}^k \subseteq \mathbb{R}^k$. -/
def signCube (k : ℕ) : Set (Fin k → ℝ) :=
  {v | ∀ j : Fin k, v j = 1 ∨ v j = -1}

lemma signCube_def (k : ℕ) :
    signCube k = {v | ∀ j : Fin k, v j = 1 ∨ v j = -1} := by rfl

@[simp, grind =]
lemma mem_signCube_iff {k : ℕ} {v : Fin k → ℝ} :
    v ∈ signCube k ↔ ∀ j : Fin k, v j = 1 ∨ v j = -1 := by rfl

/-- Map a Boolean tuple `b : Fin k → Bool` to its $\pm 1$ sign vector in `ℝ^k`. -/
def boolToSign {k : ℕ} (b : Fin k → Bool) : Fin k → ℝ :=
  fun j ↦ if b j then 1 else -1

lemma boolToSign_def {k : ℕ} (b : Fin k → Bool) :
    boolToSign b = fun j ↦ if b j then 1 else -1 := by rfl

@[simp, grind =]
lemma boolToSign_apply {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    boolToSign b j = if b j then 1 else -1 := by rfl

/-- Every `boolToSign b` belongs to `signCube k`. -/
theorem boolToSign_mem_signCube {k : ℕ} (b : Fin k → Bool) :
    boolToSign b ∈ signCube k := by
  intro j
  by_cases hb : b j <;> simp [hb]

/-- `boolToSign` is injective on `Fin k → Bool`. -/
theorem boolToSign_injective (k : ℕ) :
    Function.Injective (boolToSign (k := k)) := by
  intro b₁ b₂ h
  ext j
  have hj := congr_fun h j
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j <;> simp [hb₁, hb₂] at hj ⊢ <;> norm_num at hj

/-- Finite enumeration of $\mathcal{H}_k = \{\pm 1\}^k$ as a `Finset (Fin k → ℝ)`. -/
def signCubeFinset (k : ℕ) : Finset (Fin k → ℝ) :=
  Finset.univ.map ⟨boolToSign, boolToSign_injective k⟩

lemma signCubeFinset_def (k : ℕ) :
    signCubeFinset k = Finset.univ.map ⟨boolToSign, boolToSign_injective k⟩ := by rfl

/-- Coercing `signCubeFinset k` to `Set (Fin k → ℝ)` recovers `signCube k`. -/
@[simp]
theorem coe_signCubeFinset (k : ℕ) :
    (signCubeFinset k : Set (Fin k → ℝ)) = signCube k := by
  ext v
  simp only [signCubeFinset_def, Finset.coe_map, Finset.coe_univ, Function.Embedding.coeFn_mk,
    Set.image_univ, Set.mem_range, mem_signCube_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact boolToSign_mem_signCube b
  · intro hv
    refine ⟨fun j ↦ decide (v j = 1), ?_⟩
    ext j
    rcases hv j with h1 | hm1
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1, hne]

@[simp]
lemma mem_signCubeFinset_iff {k : ℕ} {v : Fin k → ℝ} :
    v ∈ signCubeFinset k ↔ v ∈ signCube k := by
  rw [← Finset.mem_coe, coe_signCubeFinset]

/-- `signCubeFinset k` has cardinality $2^k$. -/
@[simp]
theorem card_signCubeFinset (k : ℕ) :
    (signCubeFinset k).card = 2 ^ k := by
  simp [signCubeFinset_def]

/-- Coordinatewise sign vector mapping nonnegative coordinates to `1` and negative coordinates to
`-1`. -/
noncomputable def signVec {k : ℕ} (w : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ if 0 ≤ w j then 1 else -1

lemma signVec_def {k : ℕ} (w : Fin k → ℝ) :
    signVec w = fun j ↦ if 0 ≤ w j then 1 else -1 := by rfl

@[simp, grind =]
lemma signVec_apply {k : ℕ} (w : Fin k → ℝ) (j : Fin k) :
    signVec w j = if 0 ≤ w j then 1 else -1 := by rfl

/-- `signVec w` always lies in `signCube k`. -/
theorem signVec_mem_signCube {k : ℕ} (w : Fin k → ℝ) :
    signVec w ∈ signCube k := by
  intro j
  by_cases h : 0 ≤ w j <;> simp [h]

/-- Coordinate-flipped vector obtained from `v : Fin k → ℝ` by negating coordinate `j` and leaving
all other coordinates unchanged. -/
def flipSignCoord {k : ℕ} (v : Fin k → ℝ) (j : Fin k) : Fin k → ℝ :=
  fun i ↦ if i = j then -v j else v i

lemma flipSignCoord_def {k : ℕ} (v : Fin k → ℝ) (j : Fin k) :
    flipSignCoord v j = fun i ↦ if i = j then -v j else v i := by rfl

@[simp, grind =]
lemma flipSignCoord_apply {k : ℕ} (v : Fin k → ℝ) (j i : Fin k) :
    flipSignCoord v j i = if i = j then -v j else v i := by rfl

/-- Flipping one coordinate preserves membership in `signCube k`. -/
theorem flipSignCoord_mem_signCube {k : ℕ} {v : Fin k → ℝ} (hv : v ∈ signCube k) (j : Fin k) :
    flipSignCoord v j ∈ signCube k := by
  intro i
  by_cases hij : i = j
  · subst hij
    rcases hv i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · simp [hij, hv i]

private lemma mem_extremePoints_convexHull_of_strictMax_linear {E : Type*}
    [AddCommGroup E] [Module ℝ E] {S : Set E} {s₀ : E} (hs₀ : s₀ ∈ S) (L : E →ₗ[ℝ] ℝ)
    (hmax : ∀ s ∈ S, s ≠ s₀ → L s < L s₀) :
    s₀ ∈ (convexHull ℝ S).extremePoints ℝ := by
  let C : Set E := {u : E | L u ≤ L s₀ ∧ (L u = L s₀ → u = s₀)}
  have hSC : S ⊆ C := fun s hs ↦ by
    by_cases hne : s = s₀
    · exact hne ▸ ⟨le_rfl, fun _ ↦ rfl⟩
    · exact ⟨(hmax s hs hne).le, fun heq ↦ absurd heq (hmax s hs hne).ne⟩
  have hConv : Convex ℝ C := by
    intro u ⟨hu_le, hu_eq⟩ v ⟨hv_le, hv_eq⟩ a b ha hb hab
    have hLuv : L (a • u + b • v) = a * L u + b * L v := by simp
    have hau : a * L u ≤ a * L s₀ := mul_le_mul_of_nonneg_left hu_le ha
    have hbv : b * L v ≤ b * L s₀ := mul_le_mul_of_nonneg_left hv_le hb
    have hsum : a * L s₀ + b * L s₀ = L s₀ := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith, fun heq ↦ ?_⟩
    rw [hLuv] at heq
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul] at heq ⊢
      exact hv_eq heq
    · have hLu : L u = L s₀ := by
        by_contra hne
        have : a * L u < a * L s₀ := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu_le hne) ha_pos
        linarith
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hu_eq hLu
      · have hLv : L v = L s₀ := by
          by_contra hne
          have : b * L v < b * L s₀ := mul_lt_mul_of_pos_left (lt_of_le_of_ne hv_le hne) hb_pos
          linarith
        rw [hu_eq hLu, hv_eq hLv, ← add_smul, hab, one_smul]
  have hHull : convexHull ℝ S ⊆ C := convexHull_min hSC hConv
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ S hs₀, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
  rcases hHull hx₁ with ⟨hx₁_le, hx₁_eq⟩
  rcases hHull hx₂ with ⟨hx₂_le, _⟩
  have hL : a * L x₁ + b * L x₂ = L s₀ := by simpa using congr_arg L heq
  have hsum : a * L s₀ + b * L s₀ = L s₀ := by rw [← add_mul, hab, one_mul]
  have hbv : b * L x₂ ≤ b * L s₀ := mul_le_mul_of_nonneg_left hx₂_le hb.le
  apply hx₁_eq
  by_contra hne
  have : a * L x₁ < a * L s₀ := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx₁_le hne) ha
  linarith

private lemma signCube_sq_eq_one {k : ℕ} {v : Fin k → ℝ} (hv : v ∈ signCube k) (j : Fin k) :
    v j * v j = 1 := by
  rcases hv j with h | h <;> simp [h]

private lemma signCube_mul_le_one {k : ℕ} {u v : Fin k → ℝ} (hu : u ∈ signCube k)
    (hv : v ∈ signCube k) (j : Fin k) :
    u j * v j ≤ 1 := by
  rcases hu j with h1 | h1 <;> rcases hv j with h2 | h2 <;> norm_num [h1, h2]

private lemma signCube_mul_eq_neg_one_of_ne {k : ℕ} {u v : Fin k → ℝ} (hu : u ∈ signCube k)
    (hv : v ∈ signCube k) {j : Fin k} (hne : v j ≠ u j) :
    u j * v j = -1 := by
  rcases hu j with h1 | h1 <;> rcases hv j with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · norm_num [h1, h2]
  · norm_num [h1, h2]
  · exact absurd (h2.trans h1.symm) hne

/-- Counterexample when zero coordinates are present: on $k = 4$, there exist a symmetric matrix
$M \in \mathbb{R}^{4 \times 4}$ of rank $\le 2 = 4 - 2$ and a nonzero kernel vector
$w = (2, 1, 0, 0)$ whose smallest-magnitude nonzero coordinate has absolute value $1$ and which has
a coordinate of absolute value $> 1$, yet every sign completion $\widetilde{n} \in \mathcal{H}_4$
agreeing in sign with $w$ on its nonzero coordinates IS an extreme point of
$\mathrm{conv}(\mathcal{H}_4 \cup \{w\})$. -/
theorem claim_zero_coord_counterexample :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      M.rank + 2 ≤ 4 ∧
      w ≠ 0 ∧
      Mᵀ.mulVec w = 0 ∧
      M.mulVec w = 0 ∧
      (∀ j : Fin 4, w j = 0 ∨ 1 ≤ |w j|) ∧
      |w 1| = 1 ∧
      (∃ j₀ : Fin 4, 1 < |w j₀|) ∧
      ∀ nTilde ∈ signCube 4,
        (∀ j : Fin 4, w j ≠ 0 → nTilde j = signVec w j) →
        nTilde ∈ (convexHull ℝ (signCube 4 ∪ {w})).extremePoints ℝ := by
  let B : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of ![![(1 : ℝ), -2, 0, 0], ![(0 : ℝ), 0, 1, 0]]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Bᵀ * B
  let w : Fin 4 → ℝ := ![(2 : ℝ), 1, 0, 0]
  have hBw : B.mulVec w = 0 := by
    ext i
    fin_cases i <;> simp [B, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hMw : M.mulVec w = 0 := by
    dsimp only [M]
    rw [← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_zero]
  refine ⟨M, w, ?_, ?_, ?_, hMw, ?_, by norm_num [w], ⟨0, by norm_num [w]⟩, ?_⟩
  · have h1 : M.rank ≤ Bᵀ.rank := Matrix.rank_mul_le_left Bᵀ B
    have h2 : Bᵀ.rank ≤ 2 := Matrix.rank_le_width Bᵀ
    omega
  · intro hw
    have h0 : w 0 = 0 := congr_fun hw 0
    norm_num [w] at h0
  · have hsymm : Mᵀ = M := by simp [M, Matrix.transpose_mul]
    rw [hsymm, hMw]
  · intro j
    fin_cases j <;> simp [w]
  · intro nTilde hnCube hnSign
    have hn0 : nTilde 0 = 1 := by simpa [w, signVec] using hnSign 0 (by norm_num [w])
    have hn1 : nTilde 1 = 1 := by simpa [w, signVec] using hnSign 1 (by norm_num [w])
    let cVec : Fin 4 → ℝ := ![(1 / 3 : ℝ), 1, nTilde 2, nTilde 3]
    let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ dotProduct cVec z
        map_add' := fun x y ↦ dotProduct_add cVec x y
        map_smul' := fun r x ↦ by simp [dotProduct_smul] }
    have hLeval : ∀ z : Fin 4 → ℝ,
        L z = (1 / 3 : ℝ) * z 0 + z 1 + nTilde 2 * z 2 + nTilde 3 * z 3 := by
      intro z
      change dotProduct cVec z = _
      simp [cVec, dotProduct, Fin.sum_univ_four]
    have hLn : L nTilde = 10 / 3 := by
      rw [hLeval, hn0, hn1, signCube_sq_eq_one hnCube 2, signCube_sq_eq_one hnCube 3]
      norm_num
    refine mem_extremePoints_convexHull_of_strictMax_linear (Set.mem_union_left _ hnCube) L ?_
    intro s hs hs_ne
    rcases hs with hsCube | rfl
    · have hex : ∃ j : Fin 4, s j ≠ nTilde j := by
        by_contra hAll
        push Not at hAll
        exact hs_ne (funext hAll)
      have hs0_le : s 0 ≤ 1 := by rcases hsCube 0 with h | h <;> linarith
      have hs1_le : s 1 ≤ 1 := by rcases hsCube 1 with h | h <;> linarith
      have hs2_le : nTilde 2 * s 2 ≤ 1 := signCube_mul_le_one hnCube hsCube 2
      have hs3_le : nTilde 3 * s 3 ≤ 1 := signCube_mul_le_one hnCube hsCube 3
      rw [hLeval s, hLn]
      rcases hex with ⟨j, hj⟩
      fin_cases j
      · have hs0 : s 0 = -1 := by
          rcases hsCube 0 with h | h
          · exact absurd (h.trans hn0.symm) hj
          · exact h
        linarith
      · have hs1 : s 1 = -1 := by
          rcases hsCube 1 with h | h
          · exact absurd (h.trans hn1.symm) hj
          · exact h
        linarith
      · have hs2 : nTilde 2 * s 2 = -1 := signCube_mul_eq_neg_one_of_ne hnCube hsCube hj
        linarith
      · have hs3 : nTilde 3 * s 3 = -1 := signCube_mul_eq_neg_one_of_ne hnCube hsCube hj
        linarith
    · rw [hLeval w, hLn]
      norm_num [w]

/-- Sharp convex-hull non-extremality claim for vectors without zero coordinates: if every
coordinate of `w : Fin k → ℝ` satisfies `1 ≤ |w j|` and at least one coordinate satisfies
`1 < |w j₀|`, then `signVec w` lies in `signCube k`, belongs to `convexHull ℝ (signCube k ∪ {w})`,
and is NOT an extreme point of `convexHull ℝ (signCube k ∪ {w})`. -/
theorem claim_sign_mem_convexHull_not_extremePoints {k : ℕ} {w : Fin k → ℝ}
    (hw_ge : ∀ j : Fin k, 1 ≤ |w j|) (hw_gt : ∃ j₀ : Fin k, 1 < |w j₀|) :
    signVec w ∈ signCube k ∧
      signVec w ∈ convexHull ℝ (signCube k ∪ {w}) ∧
      signVec w ∉ (convexHull ℝ (signCube k ∪ {w})).extremePoints ℝ := by
  have hnCube : signVec w ∈ signCube k := signVec_mem_signCube w
  have hnHull : signVec w ∈ convexHull ℝ (signCube k ∪ {w}) :=
    subset_convexHull ℝ _ (Set.mem_union_left _ hnCube)
  refine ⟨hnCube, hnHull, ?_⟩
  rcases hw_gt with ⟨j₀, hj₀⟩
  let α : Fin k → ℝ := fun j ↦ (|w j| - 1) / 2
  have hα_nonneg : ∀ j : Fin k, 0 ≤ α j := fun j ↦ by dsimp only [α]; linarith [hw_ge j]
  have hα_pos_j₀ : 0 < α j₀ := by dsimp only [α]; linarith
  let S : ℝ := ∑ j : Fin k, α j
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hα_pos_j₀ (Finset.single_le_sum (fun j _ ↦ hα_nonneg j) (Finset.mem_univ j₀))
  let D : ℝ := 1 + S
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hw_decomp : ∀ i : Fin k, w i = |w i| * signVec w i := by
    intro i
    by_cases hnonneg : 0 ≤ w i
    · simp [signVec_apply, hnonneg, abs_of_nonneg hnonneg]
    · push Not at hnonneg
      simp [signVec_apply, hnonneg.not_ge, abs_of_neg hnonneg]
  have hIdent : w + ∑ j : Fin k, α j • flipSignCoord (signVec w) j = D • signVec w := by
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, flipSignCoord_apply]
    have hflip : ∀ j : Fin k,
        α j * (if i = j then -signVec w j else signVec w i) =
          α j * signVec w i - if j = i then 2 * α i * signVec w i else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, sub_zero]
    simp_rw [hflip]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hw_decomp i]
    dsimp only [D, S, α]
    ring
  let q : Fin k → ℝ := Finset.univ.centerMass α (fun j ↦ flipSignCoord (signVec w) j)
  have hq_mem : q ∈ convexHull ℝ (signCube k ∪ {w}) :=
    Finset.univ.centerMass_mem_convexHull (fun j _ ↦ hα_nonneg j) hS_pos
      (fun j _ ↦ Set.mem_union_left _ (flipSignCoord_mem_signCube hnCube j))
  have hw_mem : w ∈ convexHull ℝ (signCube k ∪ {w}) :=
    subset_convexHull ℝ _ (Set.mem_union_right _ rfl)
  have hSq : S • q = ∑ j : Fin k, α j • flipSignCoord (signVec w) j := by
    dsimp only [q, Finset.centerMass, S]
    rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
  have hSeg : signVec w ∈ openSegment ℝ w q := by
    refine ⟨1 / D, S / D, by positivity, by positivity, by dsimp only [D]; field_simp [hD_pos.ne'],
      ?_⟩
    have hcomb : (1 / D) • w + (S / D) • q = D⁻¹ • (w + S • q) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb, hSq, hIdent, smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
  have hw_ne : w ≠ signVec w := by
    intro heq
    have h1 : |w j₀| = |signVec w j₀| := congr_arg abs (congr_fun heq j₀)
    have h2 : |signVec w j₀| = 1 := by rcases hnCube j₀ with h | h <;> rw [h] <;> norm_num
    linarith
  intro hExt
  rw [mem_extremePoints_iff_left] at hExt
  exact hw_ne (hExt.2 w hw_mem q hq_mem hSeg)

/-! ### Low-Rank Bilinear-Quadratic Impossibility (`lemma_lowrank`) -/

/-- The bilinear-quadratic attention score form
$f(x, y) = x^T M^\times y + y^T \overline{M}^\times y + (m^\times)^T x + (\overline{m}^\times)^T y
+ c^\times$ on $\mathbb{R}^k \times \mathbb{R}^k$. -/
def quadScoreForm {k : ℕ} (Mcross Mbar : Matrix (Fin k) (Fin k) ℝ)
    (mcross mbar : Fin k → ℝ) (ccross : ℝ) (x y : Fin k → ℝ) : ℝ :=
  dotProduct x (Mcross.mulVec y) + dotProduct y (Mbar.mulVec y) +
    dotProduct mcross x + dotProduct mbar y + ccross

lemma quadScoreForm_def {k : ℕ} (Mcross Mbar : Matrix (Fin k) (Fin k) ℝ)
    (mcross mbar : Fin k → ℝ) (ccross : ℝ) (x y : Fin k → ℝ) :
    quadScoreForm Mcross Mbar mcross mbar ccross x y =
      dotProduct x (Mcross.mulVec y) + dotProduct y (Mbar.mulVec y) +
        dotProduct mcross x + dotProduct mbar y + ccross := by rfl

@[simp, grind =]
lemma quadScoreForm_apply {k : ℕ} (Mcross Mbar : Matrix (Fin k) (Fin k) ℝ)
    (mcross mbar : Fin k → ℝ) (ccross : ℝ) (x y : Fin k → ℝ) :
    quadScoreForm Mcross Mbar mcross mbar ccross x y =
      dotProduct x (Mcross.mulVec y) + dotProduct y (Mbar.mulVec y) +
        dotProduct mcross x + dotProduct mbar y + ccross := by rfl

private noncomputable def cubeProdWeight {k : ℕ} (u : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, ((1 + boolToSign b j * u j) / 2)

private lemma cubeProdWeight_nonneg {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j : Fin k, |u j| ≤ 1)
    (b : Fin k → Bool) :
    0 ≤ cubeProdWeight u b := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases abs_le.mp (hu j) with ⟨hl, hr⟩
  by_cases hb : b j <;> simp [hb] <;> linarith

private lemma sum_cubeProdWeight {k : ℕ} (u : Fin k → ℝ) :
    ∑ b : Fin k → Bool, cubeProdWeight u b = 1 := by
  let G : Fin k → Bool → ℝ := fun j c ↦ (1 + (if c then (1 : ℝ) else -1) * u j) / 2
  have hG : ∀ b : Fin k → Bool, cubeProdWeight u b = ∏ j : Fin k, G j (b j) := fun _ ↦ rfl
  simp_rw [hG]
  have hpi : (Finset.univ : Finset (Fin k → Bool)) =
      Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset Bool)) :=
    Fintype.piFinset_univ.symm
  rw [hpi, ← Finset.prod_univ_sum]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp [G]
  ring

private lemma sum_cubeProdWeight_smul {k : ℕ} (u : Fin k → ℝ) :
    ∑ b : Fin k → Bool, cubeProdWeight u b • boolToSign b = u := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let F : Fin k → Bool → ℝ := fun j c ↦
    ((1 + (if c then (1 : ℝ) else -1) * u j) / 2) *
      (if j = i then (if c then (1 : ℝ) else -1) else 1)
  have hterm : ∀ b : Fin k → Bool,
      cubeProdWeight u b * boolToSign b i = ∏ j : Fin k, F j (b j) := by
    intro b
    dsimp only [F, cubeProdWeight, boolToSign_apply]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  simp_rw [hterm]
  have hpi : (Finset.univ : Finset (Fin k → Bool)) =
      Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset Bool)) :=
    Fintype.piFinset_univ.symm
  rw [hpi, ← Finset.prod_univ_sum]
  have hinner : ∀ j : Fin k, ∑ c : Bool, F j c = if j = i then u i else 1 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [F]; ring
    · simp [F, hji]; ring
  simp_rw [hinner]
  simp

/-- Existential form of the low-rank bilinear-quadratic impossibility lemma: whenever
`Mcross.rank + 2 ≤ k`, there exist `y ∈ signCube k` and `x ∈ signCube k` with `x ≠ y` such that
`quadScoreForm Mcross Mbar mcross mbar ccross y y ≤
quadScoreForm Mcross Mbar mcross mbar ccross x y`. -/
theorem lemma_lowrank_exists {k : ℕ} (Mcross Mbar : Matrix (Fin k) (Fin k) ℝ)
    (mcross mbar : Fin k → ℝ) (ccross : ℝ) (hRank : Mcross.rank + 2 ≤ k) :
    ∃ y ∈ signCube k, ∃ x ∈ signCube k,
      x ≠ y ∧
        quadScoreForm Mcross Mbar mcross mbar ccross y y ≤
          quadScoreForm Mcross Mbar mcross mbar ccross x y := by
  have hk2 : 2 ≤ k := by omega
  let K₁ : Submodule ℝ (Fin k → ℝ) := LinearMap.ker Mcrossᵀ.mulVecLin
  have hK₁_dim : 2 ≤ Module.finrank ℝ K₁ := by
    have hrr := LinearMap.finrank_range_add_finrank_ker Mcrossᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrr
    have hrt : Module.finrank ℝ (LinearMap.range Mcrossᵀ.mulVecLin) = Mcross.rank :=
      Matrix.rank_transpose Mcross
    dsimp only [K₁]
    omega
  let φ₂ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ dotProduct mcross x
      map_add' := fun x y ↦ dotProduct_add mcross x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  let ψ : K₁ →ₗ[ℝ] ℝ := φ₂.domRestrict K₁
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ψ) := by
    have hrr := LinearMap.finrank_range_add_finrank_ker ψ
    have hr_le : Module.finrank ℝ (LinearMap.range ψ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    omega
  obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  let n : Fin k → ℝ := v.1.1
  have hn_ne : n ≠ 0 := fun h0 ↦ hv_ne (by ext j; exact congr_fun h0 j)
  have hn_M : Mcrossᵀ.mulVec n = 0 := v.1.2
  have hn_m : dotProduct mcross n = 0 := v.2
  obtain ⟨jStar, _, hjStar_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin k ↦ |n j|) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hjStar_pos : 0 < |n jStar| := by
    have hex : ∃ j : Fin k, n j ≠ 0 := by
      by_contra hAll; push Not at hAll; exact hn_ne (funext hAll)
    rcases hex with ⟨j₀, hj₀⟩
    exact lt_of_lt_of_le (abs_pos.mpr hj₀) (hjStar_max j₀ (Finset.mem_univ j₀))
  let z : Fin k → ℝ := (|n jStar|)⁻¹ • n
  have hz_le : ∀ j : Fin k, |z j| ≤ 1 := fun j ↦ by
    dsimp only [z]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hjStar_pos)]
    exact (inv_mul_le_iff₀ hjStar_pos).mpr (by simpa using hjStar_max j (Finset.mem_univ j))
  have hz_jStar : |z jStar| = 1 := by
    dsimp only [z]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hjStar_pos),
      inv_mul_cancel₀ hjStar_pos.ne']
  have hz_M : ∀ w : Fin k → ℝ, dotProduct z (Mcross.mulVec w) = 0 := fun w ↦ by
    dsimp only [z]
    rw [smul_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hn_M,
      zero_dotProduct, smul_eq_mul, mul_zero]
  have hz_m : dotProduct mcross z = 0 := by
    dsimp only [z]; rw [dotProduct_smul, hn_m, smul_eq_mul, mul_zero]
  let y : Fin k → ℝ := signVec z
  have hyCube : y ∈ signCube k := signVec_mem_signCube z
  let u : Fin k → ℝ := y - z
  have hu_le : ∀ j : Fin k, |u j| ≤ 1 := fun j ↦ by
    rcases abs_le.mp (hz_le j) with ⟨hzl, hzr⟩
    rw [abs_le]
    dsimp only [u, y]
    by_cases hz0 : 0 ≤ z j
    · simp only [Pi.sub_apply, signVec_apply, hz0, ↓reduceIte]; constructor <;> linarith
    · push Not at hz0
      simp only [Pi.sub_apply, signVec_apply, hz0.not_ge, ↓reduceIte]; constructor <;> linarith
  have hu_jStar : u jStar = 0 := by
    change signVec z jStar - z jStar = 0
    rcases eq_or_eq_neg_of_abs_eq hz_jStar with h1 | hm1
    · norm_num [signVec_apply, h1]
    · norm_num [signVec_apply, hm1]
  have hu_ne_y : u ≠ y := fun heq ↦ by
    have h0 : y jStar = 0 := heq ▸ hu_jStar
    rcases hyCube jStar with h1 | hm1 <;> linarith
  have hex_b : ∃ b₀ : Fin k → Bool, 0 < cubeProdWeight u b₀ ∧ boolToSign b₀ ≠ y := by
    by_contra hNo
    push Not at hNo
    have hterm : ∀ b : Fin k → Bool, cubeProdWeight u b • boolToSign b = cubeProdWeight u b • y :=
      fun b ↦ by
        rcases (cubeProdWeight_nonneg hu_le b).eq_or_lt with h0 | hpos
        · rw [← h0, zero_smul, zero_smul]
        · rw [hNo b hpos]
    have hsum : u = y := by
      calc u = ∑ b : Fin k → Bool, cubeProdWeight u b • boolToSign b :=
            (sum_cubeProdWeight_smul u).symm
        _ = ∑ b : Fin k → Bool, cubeProdWeight u b • y := Finset.sum_congr rfl fun b _ ↦ hterm b
        _ = (∑ b : Fin k → Bool, cubeProdWeight u b) • y := Finset.sum_smul.symm
        _ = y := by rw [sum_cubeProdWeight u, one_smul]
    exact hu_ne_y hsum
  by_contra hNotEx
  push Not at hNotEx
  have hStrict : ∀ b : Fin k → Bool, boolToSign b ≠ y →
      quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b) y <
        quadScoreForm Mcross Mbar mcross mbar ccross y y :=
    fun b hb ↦ hNotEx y hyCube (boolToSign b) (boolToSign_mem_signCube b) hb
  have hAvg : ∑ b : Fin k → Bool,
      cubeProdWeight u b * quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b) y =
        quadScoreForm Mcross Mbar mcross mbar ccross y y := by
    let Cy : ℝ := dotProduct y (Mbar.mulVec y) + dotProduct mbar y + ccross
    have hlin : ∀ x : Fin k → ℝ, quadScoreForm Mcross Mbar mcross mbar ccross x y =
        dotProduct x (Mcross.mulVec y) + dotProduct mcross x + Cy := fun x ↦ by
      dsimp only [quadScoreForm, Cy]; ring
    simp_rw [hlin]
    have h1 : ∑ b : Fin k → Bool, cubeProdWeight u b * dotProduct (boolToSign b) (Mcross.mulVec y) =
        dotProduct u (Mcross.mulVec y) := by
      simp_rw [← smul_eq_mul, ← smul_dotProduct]; rw [← sum_dotProduct, sum_cubeProdWeight_smul]
    have h2 : ∑ b : Fin k → Bool, cubeProdWeight u b * dotProduct mcross (boolToSign b) =
        dotProduct mcross u := by
      simp_rw [← smul_eq_mul, ← dotProduct_smul]; rw [← dotProduct_sum, sum_cubeProdWeight_smul]
    have h3 : ∑ b : Fin k → Bool, cubeProdWeight u b * Cy = Cy := by
      rw [← Finset.sum_mul, sum_cubeProdWeight, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    change dotProduct (y - z) (Mcross.mulVec y) + dotProduct mcross (y - z) + Cy = _
    rw [sub_dotProduct, dotProduct_sub, hz_M y, hz_m]
    ring
  have hZeroDiff : ∑ b : Fin k → Bool, cubeProdWeight u b *
      (quadScoreForm Mcross Mbar mcross mbar ccross y y -
        quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b) y) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cubeProdWeight, one_mul, hAvg,
      sub_self]
  rcases hex_b with ⟨b₀, hb₀_pos, hb₀_ne⟩
  have hterm_nonneg : ∀ b : Fin k → Bool, 0 ≤ cubeProdWeight u b *
      (quadScoreForm Mcross Mbar mcross mbar ccross y y -
        quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b) y) := fun b ↦ by
    refine mul_nonneg (cubeProdWeight_nonneg hu_le b) ?_
    by_cases hby : boolToSign b = y
    · rw [hby, sub_self]
    · linarith [hStrict b hby]
  have hb₀_strict : 0 < cubeProdWeight u b₀ *
      (quadScoreForm Mcross Mbar mcross mbar ccross y y -
        quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b₀) y) :=
    mul_pos hb₀_pos (sub_pos.mpr (hStrict b₀ hb₀_ne))
  have hle_zero : cubeProdWeight u b₀ *
      (quadScoreForm Mcross Mbar mcross mbar ccross y y -
        quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign b₀) y) ≤ 0 := by
    rw [← hZeroDiff]
    exact Finset.single_le_sum (fun b _ ↦ hterm_nonneg b) (Finset.mem_univ b₀)
  linarith

/-- Low-rank bilinear-quadratic impossibility lemma: if `Mcross.rank + 2 ≤ k`, then
`quadScoreForm Mcross Mbar mcross mbar ccross` cannot have `x = y` as its strict unique maximizer
over `x ∈ signCube k` for every `y ∈ signCube k`. -/
theorem lemma_lowrank {k : ℕ} (Mcross Mbar : Matrix (Fin k) (Fin k) ℝ)
    (mcross mbar : Fin k → ℝ) (ccross : ℝ) (hRank : Mcross.rank + 2 ≤ k) :
    ¬ ∀ y ∈ signCube k, ∀ x ∈ signCube k,
      x ≠ y →
        quadScoreForm Mcross Mbar mcross mbar ccross x y <
          quadScoreForm Mcross Mbar mcross mbar ccross y y := by
  intro hAll
  rcases lemma_lowrank_exists Mcross Mbar mcross mbar ccross hRank with
    ⟨y, hy, x, hx, hne, hge⟩
  linarith [hAll y hy x hx hne]

/-! ### Inductive Rank Factorization and Conditional Lower Bounds -/

/-- Embed a Boolean sequence `b : Fin T → Bool` into the two-symbol subset `{0, 1} ⊆ Fin S` when
`2 ≤ S`. -/
def binSeq {S T : ℕ} (hS : 2 ≤ S) (b : Fin T → Bool) : Fin T → Fin S :=
  fun t ↦ if b t then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma binSeq_def {S T : ℕ} (hS : 2 ≤ S) (b : Fin T → Bool) :
    binSeq hS b = fun t ↦ if b t then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by rfl

@[simp, grind =]
lemma binSeq_apply {S T : ℕ} (hS : 2 ≤ S) (b : Fin T → Bool) (t : Fin T) :
    binSeq hS b t = if b t then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by rfl

private lemma emb_binSeq_eq {S T d : ℕ} (hS : 2 ≤ S) (emb : Fin S → Fin d → ℝ)
    (b : Fin T → Bool) (t : Fin T) :
    emb (binSeq hS b t) =
      (1 / 2 : ℝ) • (emb ⟨1, by omega⟩ + emb ⟨0, by omega⟩) +
        boolToSign b t • ((1 / 2 : ℝ) • (emb ⟨1, by omega⟩ - emb ⟨0, by omega⟩)) := by
  ext a
  by_cases hb : b t <;> simp [hb] <;> ring

/-- Inductive low-rank affine factorization of `hiddenAt` on binary sequences under
`SatisfiesPosOnlyAttn`: after `m ≤ L - 1` attention-only layers, the hidden state at position `n`
is an affine function of `boolToSign b ∈ {±1}^T` whose linear part sums `R = ∏ ℓ : Fin m,
(H ℓ + 1)` rank-one terms with position-independent column vectors `uFactor r` and causally masked
row vectors `vFactor n r`. -/
theorem hiddenAt_binSeq_factorization {S L d T : ℕ} {H : Fin L → ℕ}
    (hS : 2 ≤ S) (M : AttentionOnlyTransformer S L d H) (hPos : SatisfiesPosOnlyAttn M T)
    (m : ℕ) (hm : m ≤ L - 1) :
    ∃ (R : ℕ) (mVec : Fin T → Fin d → ℝ) (uFactor : Fin R → Fin d → ℝ)
      (vFactor : Fin T → Fin R → Fin T → ℝ),
      R = (∏ ℓ : Fin m, (H ⟨ℓ.val, by omega⟩ + 1)) ∧
      (∀ (n j : Fin T) (r : Fin R), n.val < j.val → vFactor n r j = 0) ∧
      ∀ (b : Fin T → Bool) (n : Fin T),
        M.hiddenAt (binSeq hS b) m (by omega) n =
          mVec n + ∑ r : Fin R, dotProduct (vFactor n r) (boolToSign b) • uFactor r := by
  have hPosFn := satisfiesPosOnlyAttn_iff.mp hPos
  induction m with
  | zero =>
    refine ⟨1, fun _ ↦ (1 / 2 : ℝ) • (M.emb ⟨1, by omega⟩ + M.emb ⟨0, by omega⟩),
      fun _ ↦ (1 / 2 : ℝ) • (M.emb ⟨1, by omega⟩ - M.emb ⟨0, by omega⟩),
      fun n _ j ↦ if j = n then 1 else 0, by simp, ?_, ?_⟩
    · intro n j _ hlt
      have hne : j ≠ n := fun h ↦ by subst h; omega
      simp [hne]
    · intro b n
      simp only [AttentionOnlyTransformer.hiddenAt_zero, Fin.sum_univ_one, dotProduct,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact emb_binSeq_eq hS M.emb b n
  | succ m ih =>
    have hm_le : m ≤ L - 1 := by omega
    have hm_lt_L : m + 1 < L := by omega
    rcases ih hm_le with ⟨R, mVec, uFactor, vFactor, hR, hvMask, hDecomp⟩
    let ℓm : Fin L := ⟨m, by omega⟩
    let seq₀ : Fin T → Fin S := fun _ ↦ ⟨0, by omega⟩
    let α : Fin (H ℓm) → Fin T → Fin T → ℝ := fun h n i ↦
      ((M.layers ℓm).heads h).attnWeights (M.hiddenAt seq₀ m (by omega)) n i
    have hα_eq : ∀ (b : Fin T → Bool) (h : Fin (H ℓm)) (n i : Fin T),
        ((M.layers ℓm).heads h).attnWeights (M.hiddenAt (binSeq hS b) m (by omega)) n i =
          α h n i :=
      fun b h n i ↦ hPosFn ℓm hm_lt_L h (binSeq hS b) seq₀ n i
    let B : Fin (H ℓm) → Matrix (Fin d) (Fin d) ℝ :=
      fun h ↦ (M.layers ℓm).wOBlock h * ((M.layers ℓm).heads h).wV
    let R' : ℕ := (H ℓm + 1) * R
    let mVec' : Fin T → Fin d → ℝ := fun n ↦
      mVec n + ∑ h : Fin (H ℓm), ∑ i ∈ NeuralNetwork.causalMask T n,
        α h n i • (B h).mulVec (mVec i + ((M.layers ℓm).heads h).posV (n.val - i.val))
    let uPair : Fin (H ℓm + 1) × Fin R → Fin d → ℝ := fun p ↦
      Fin.cases (uFactor p.2) (fun h ↦ (B h).mulVec (uFactor p.2)) p.1
    let vPair : Fin T → Fin (H ℓm + 1) × Fin R → Fin T → ℝ := fun n p ↦
      Fin.cases (vFactor n p.2)
        (fun h j ↦ ∑ i ∈ NeuralNetwork.causalMask T n, α h n i * vFactor i p.2 j) p.1
    let uFactor' : Fin R' → Fin d → ℝ := fun q ↦ uPair (finProdFinEquiv.symm q)
    let vFactor' : Fin T → Fin R' → Fin T → ℝ := fun n q ↦ vPair n (finProdFinEquiv.symm q)
    refine ⟨R', mVec', uFactor', vFactor', ?_, ?_, ?_⟩
    · conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← hR, mul_comm]
    · intro n j q hlt
      dsimp only [vFactor', vPair]
      rcases finProdFinEquiv.symm q with ⟨c, r⟩
      refine Fin.cases ?_ ?_ c
      · exact hvMask n j r hlt
      · intro h
        simp only [Fin.cases_succ]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i.val ≤ n.val := NeuralNetwork.mem_causalMask_iff.mp hi
        rw [hvMask i j r (by omega), mul_zero]
    · intro b n
      have hHead : ∀ h : Fin (H ℓm),
          ((M.layers ℓm).wOBlock h).mulVec
            (((M.layers ℓm).heads h).eval (M.hiddenAt (binSeq hS b) m (by omega)) n) =
            (∑ i ∈ NeuralNetwork.causalMask T n,
              α h n i • (B h).mulVec (mVec i + ((M.layers ℓm).heads h).posV (n.val - i.val))) +
            ∑ r : Fin R,
              dotProduct (fun j ↦ ∑ i ∈ NeuralNetwork.causalMask T n, α h n i * vFactor i r j)
                (boolToSign b) • (B h).mulVec (uFactor r) := by
        intro h
        rw [RelPosHead.eval_def, Matrix.mulVec_sum]
        have hterm : ∀ i ∈ NeuralNetwork.causalMask T n,
            ((M.layers ℓm).wOBlock h).mulVec
              (((M.layers ℓm).heads h).attnWeights (M.hiddenAt (binSeq hS b) m (by omega)) n i •
                ((M.layers ℓm).heads h).wV.mulVec
                  (M.hiddenAt (binSeq hS b) m (by omega) i +
                    ((M.layers ℓm).heads h).posV (n.val - i.val))) =
              α h n i • (B h).mulVec (mVec i + ((M.layers ℓm).heads h).posV (n.val - i.val)) +
                ∑ r : Fin R,
                  (α h n i * dotProduct (vFactor i r) (boolToSign b)) •
                    (B h).mulVec (uFactor r) := by
          intro i _
          rw [hα_eq b h n i, hDecomp b i, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          change α h n i • (B h).mulVec
              ((mVec i + ∑ r : Fin R, dotProduct (vFactor i r) (boolToSign b) • uFactor r) +
                ((M.layers ℓm).heads h).posV (n.val - i.val)) = _
          have hsplit :
              (mVec i + ∑ r : Fin R, dotProduct (vFactor i r) (boolToSign b) • uFactor r) +
                ((M.layers ℓm).heads h).posV (n.val - i.val) =
              (mVec i + ((M.layers ℓm).heads h).posV (n.val - i.val)) +
                ∑ r : Fin R, dotProduct (vFactor i r) (boolToSign b) • uFactor r := by abel
          rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_sum, smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mulVec_smul, smul_smul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
      have hSumR' : ∑ q : Fin R', dotProduct (vFactor' n q) (boolToSign b) • uFactor' q =
          (∑ r : Fin R, dotProduct (vFactor n r) (boolToSign b) • uFactor r) +
          ∑ h : Fin (H ℓm), ∑ r : Fin R,
            dotProduct (fun j ↦ ∑ i ∈ NeuralNetwork.causalMask T n, α h n i * vFactor i r j)
              (boolToSign b) • (B h).mulVec (uFactor r) := by
        dsimp only [uFactor', vFactor']
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
        simp [uPair, vPair]
      rw [AttentionOnlyTransformer.hiddenAt_succ, AttnOnlyLayer.eval_apply,
        AttnOnlyLayer.attnOut_eq_sum_wOBlock, hDecomp b n]
      change (mVec n + ∑ r : Fin R, dotProduct (vFactor n r) (boolToSign b) • uFactor r) +
          ∑ h : Fin (H ℓm),
            ((M.layers ℓm).wOBlock h).mulVec
              (((M.layers ℓm).heads h).eval (M.hiddenAt (binSeq hS b) m (by omega)) n) =
        mVec' n + ∑ q : Fin R', dotProduct (vFactor' n q) (boolToSign b) • uFactor' q
      simp_rw [hHead]
      rw [Finset.sum_add_distrib, hSumR']
      dsimp only [mVec']
      abel

private def extendBool {k : ℕ} (b : Fin k → Bool) (m : ℕ) : Bool :=
  if hm : m < k then b ⟨m, hm⟩ else false

private lemma extendBool_of_lt {k : ℕ} (b : Fin k → Bool) {m : ℕ} (hm : m < k) :
    extendBool b m = b ⟨m, hm⟩ := by
  simp [extendBool, hm]

private def extendZero {k : ℕ} (v : Fin k → ℝ) (m : ℕ) : ℝ :=
  if hm : m < k then v ⟨m, hm⟩ else 0

private lemma extendZero_of_lt {k : ℕ} (v : Fin k → ℝ) {m : ℕ} (hm : m < k) :
    extendZero v m = v ⟨m, hm⟩ := by
  simp [extendZero, hm]

private lemma boolToSign_extendBool {k : ℕ} (b : Fin k → Bool) {m : ℕ} (hm : m < k) :
    (if extendBool b m then (1 : ℝ) else -1) = extendZero (boolToSign b) m := by
  rw [extendBool_of_lt b hm, extendZero_of_lt (boolToSign b) hm, boolToSign_apply]

private def bWindowComb {k T : ℕ} (bx by_ : Fin k → Bool) (t : Fin T) : Bool :=
  if t.val < k then
    extendBool by_ (k - 1 - t.val)
  else if k < t.val ∧ t.val ≤ 2 * k then
    extendBool bx (2 * k - t.val)
  else
    false

private def embedQuerySign {k T : ℕ} (x : Fin k → ℝ) (t : Fin T) : ℝ :=
  if k < t.val ∧ t.val ≤ 2 * k then extendZero x (2 * k - t.val) else 0

private def embedKeySign {k T : ℕ} (y : Fin k → ℝ) (t : Fin T) : ℝ :=
  if t.val < k then extendZero y (k - 1 - t.val) else 0

private def bgSignConst (k T : ℕ) (t : Fin T) : ℝ :=
  if t.val < k then 0 else if k < t.val ∧ t.val ≤ 2 * k then 0 else -1

private lemma boolToSign_bWindowComb_eq {k T : ℕ} (bx by_ : Fin k → Bool) :
    boolToSign (bWindowComb (T := T) bx by_) =
      embedQuerySign (boolToSign bx) + embedKeySign (boolToSign by_) + bgSignConst k T := by
  ext t
  simp only [Pi.add_apply, boolToSign_apply, bWindowComb, embedQuerySign, embedKeySign, bgSignConst]
  by_cases hy : t.val < k
  · have hnotx : ¬ (k < t.val ∧ t.val ≤ 2 * k) := by omega
    have hm : k - 1 - t.val < k := by omega
    simp [hy, hnotx, boolToSign_extendBool by_ hm]
  · by_cases hx : k < t.val ∧ t.val ≤ 2 * k
    · have hm : 2 * k - t.val < k := by omega
      simp [hy, hx, boolToSign_extendBool bx hm]
    · simp [hy, hx]

private lemma dotProduct_embedQuerySign {k T : ℕ} (hk : 0 < k) (hT : 2 * k + 1 ≤ T)
    (w : Fin T → ℝ) (x : Fin k → ℝ) :
    dotProduct w (embedQuerySign x) =
      ∑ j : Fin k, w ⟨2 * k - j.val, by omega⟩ * x j := by
  let xIdx : Fin k → Fin T := fun j ↦ ⟨2 * k - j.val, by omega⟩
  have hxInj : Function.Injective xIdx := fun j₁ j₂ h ↦ by
    have hv : 2 * k - j₁.val = 2 * k - j₂.val := congr_arg Fin.val h
    ext; omega
  rw [dotProduct]
  have hsub : ∑ t : Fin T, w t * embedQuerySign x t =
      ∑ t ∈ Finset.univ.image xIdx, w t * embedQuerySign x t := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro t _ ht_not
    have hnot : ¬ (k < t.val ∧ t.val ≤ 2 * k) := fun hx ↦ ht_not <| by
      rw [Finset.mem_image]
      exact ⟨⟨2 * k - t.val, by omega⟩, Finset.mem_univ _, by ext; dsimp only [xIdx]; omega⟩
    simp [embedQuerySign, hnot]
  rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hxInj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjx : k < 2 * k - j.val ∧ 2 * k - j.val ≤ 2 * k := by omega
  have hm : 2 * k - (2 * k - j.val) < k := by omega
  have hj_eq : (⟨2 * k - (2 * k - j.val), hm⟩ : Fin k) = j := by ext; simp only; omega
  simp [xIdx, embedQuerySign, hjx, extendZero_of_lt x hm, hj_eq]

private lemma dotProduct_embedKeySign {k T : ℕ} (hk : 0 < k) (hT : 2 * k + 1 ≤ T)
    (w : Fin T → ℝ) (y : Fin k → ℝ) :
    dotProduct w (embedKeySign y) =
      ∑ j : Fin k, w ⟨k - 1 - j.val, by omega⟩ * y j := by
  let yIdx : Fin k → Fin T := fun j ↦ ⟨k - 1 - j.val, by omega⟩
  have hyInj : Function.Injective yIdx := fun j₁ j₂ h ↦ by
    have hv : k - 1 - j₁.val = k - 1 - j₂.val := congr_arg Fin.val h
    ext; omega
  rw [dotProduct]
  have hsub : ∑ t : Fin T, w t * embedKeySign y t =
      ∑ t ∈ Finset.univ.image yIdx, w t * embedKeySign y t := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro t _ ht_not
    have hnot : ¬ (t.val < k) := fun hy ↦ ht_not <| by
      rw [Finset.mem_image]
      exact ⟨⟨k - 1 - t.val, by omega⟩, Finset.mem_univ _, by ext; dsimp only [yIdx]; omega⟩
    simp [embedKeySign, hnot]
  rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hyInj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjy : k - 1 - j.val < k := by omega
  have hm : k - 1 - (k - 1 - j.val) < k := by omega
  have hj_eq : (⟨k - 1 - (k - 1 - j.val), hm⟩ : Fin k) = j := by ext; simp only; omega
  simp [yIdx, embedKeySign, hjy, extendZero_of_lt y hm, hj_eq]

private lemma mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    dotProduct (A.mulVec x) w = dotProduct x (Aᵀ.mulVec w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

/-- General conditional size lower bound on attention-only transformers: if `0 < L`, `2 ≤ S`,
`2 * k + 1 ≤ T`, `M : AttentionOnlyTransformer S L d H` satisfies `SatisfiesPosOnlyAttn M T`, and
`(∏ ℓ : Fin (L - 1), (H ⟨ℓ.val, _⟩ + 1)) + 2 ≤ k`, then no head `hLast` in the final layer can
realize either `RealizesInductionHeadQuery` or `RealizesInductionHeadGlobal`. -/
theorem theorem_lb_general {S L d k T : ℕ} {H : Fin L → ℕ}
    (hL : 0 < L) (hS : 2 ≤ S) (hT : 2 * k + 1 ≤ T)
    (M : AttentionOnlyTransformer S L d H)
    (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (hPos : SatisfiesPosOnlyAttn M T)
    (hRankBound : (∏ ℓ : Fin (L - 1), (H ⟨ℓ.val, by omega⟩ + 1)) + 2 ≤ k) :
    ¬ RealizesInductionHeadQuery hL M hLast k T ∧
      ¬ RealizesInductionHeadGlobal hL M hLast k T := by
  have hNotQuery : ¬ RealizesInductionHeadQuery hL M hLast k T := by
    intro hIH
    rw [realizesInductionHeadQuery_def] at hIH
    have hk : 0 < k := by omega
    rcases hiddenAt_binSeq_factorization hS M hPos (L - 1) le_rfl with
      ⟨R, mVec, uFactor, vFactor, hR, hvMask, hDecomp⟩
    let i₀ : Fin T := ⟨k, by omega⟩
    let n₀ : Fin T := ⟨2 * k, by omega⟩
    let Umat : Matrix (Fin d) (Fin R) ℝ := Matrix.of fun a r ↦ uFactor r a
    let Vx : Matrix (Fin R) (Fin k) ℝ :=
      Matrix.of fun r j ↦ vFactor n₀ r ⟨2 * k - j.val, by omega⟩
    let Vy_n : Matrix (Fin R) (Fin k) ℝ :=
      Matrix.of fun r j ↦ vFactor n₀ r ⟨k - 1 - j.val, by omega⟩
    let Vy_i : Matrix (Fin R) (Fin k) ℝ :=
      Matrix.of fun r j ↦ vFactor i₀ r ⟨k - 1 - j.val, by omega⟩
    have hUmat_mulVec : ∀ w : Fin R → ℝ, Umat.mulVec w = ∑ r : Fin R, w r • uFactor r := by
      intro w; ext a; simp [Umat, Matrix.mulVec, dotProduct, mul_comm]
    have hv_i₀_Ex : ∀ (r : Fin R) (x : Fin k → ℝ),
        dotProduct (vFactor i₀ r) (embedQuerySign x) = 0 := by
      intro r x
      rw [dotProduct]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hx : k < t.val ∧ t.val ≤ 2 * k
      · rw [hvMask i₀ t r hx.1, zero_mul]
      · simp [embedQuerySign, hx]
    let ci : Fin d → ℝ :=
      mVec i₀ + Umat.mulVec (fun r ↦ dotProduct (vFactor i₀ r) (bgSignConst k T))
    let cn : Fin d → ℝ :=
      mVec n₀ + Umat.mulVec (fun r ↦ dotProduct (vFactor n₀ r) (bgSignConst k T))
    have hXi₀ : ∀ bx by_ : Fin k → Bool,
        M.hiddenAt (binSeq hS (bWindowComb bx by_)) (L - 1) (Nat.sub_le L 1) i₀ =
          ci + (Umat * Vy_i).mulVec (boolToSign by_) := by
      intro bx by_
      rw [hDecomp (bWindowComb bx by_) i₀, boolToSign_bWindowComb_eq]
      have hvec : (fun r ↦ dotProduct (vFactor i₀ r)
          (embedQuerySign (boolToSign bx) + embedKeySign (boolToSign by_) + bgSignConst k T)) =
          (fun r ↦ dotProduct (vFactor i₀ r) (bgSignConst k T)) + Vy_i.mulVec (boolToSign by_) := by
        ext r
        simp only [dotProduct_add, hv_i₀_Ex r (boolToSign bx), zero_add, Pi.add_apply]
        rw [dotProduct_embedKeySign hk hT (vFactor i₀ r) (boolToSign by_), add_comm]
        simp [Vy_i, Matrix.mulVec, dotProduct]
      rw [← hUmat_mulVec, hvec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      dsimp only [ci]
      abel
    have hXn₀ : ∀ bx by_ : Fin k → Bool,
        M.hiddenAt (binSeq hS (bWindowComb bx by_)) (L - 1) (Nat.sub_le L 1) n₀ =
          cn + (Umat * Vx).mulVec (boolToSign bx) + (Umat * Vy_n).mulVec (boolToSign by_) := by
      intro bx by_
      rw [hDecomp (bWindowComb bx by_) n₀, boolToSign_bWindowComb_eq]
      have hvec : (fun r ↦ dotProduct (vFactor n₀ r)
          (embedQuerySign (boolToSign bx) + embedKeySign (boolToSign by_) + bgSignConst k T)) =
          (fun r ↦ dotProduct (vFactor n₀ r) (bgSignConst k T)) +
            Vx.mulVec (boolToSign bx) + Vy_n.mulVec (boolToSign by_) := by
        ext r
        simp only [dotProduct_add, Pi.add_apply]
        rw [dotProduct_embedQuerySign hk hT (vFactor n₀ r) (boolToSign bx),
          dotProduct_embedKeySign hk hT (vFactor n₀ r) (boolToSign by_)]
        simp only [Vx, Vy_n, Matrix.mulVec, dotProduct, Matrix.of_apply]
        ring
      rw [← hUmat_mulVec, hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      dsimp only [cn]
      abel
    let hd := (M.layers ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩).heads hLast
    let k0 : Fin d → ℝ := hd.wK.mulVec (ci + hd.posK (n₀.val - i₀.val))
    let Ky : Matrix (Fin d) (Fin k) ℝ := hd.wK * (Umat * Vy_i)
    let q0 : Fin d → ℝ := hd.wQ.mulVec cn
    let Qx : Matrix (Fin d) (Fin k) ℝ := hd.wQ * (Umat * Vx)
    let Qy : Matrix (Fin d) (Fin k) ℝ := hd.wQ * (Umat * Vy_n)
    let Mcross : Matrix (Fin k) (Fin k) ℝ := Qxᵀ * Ky
    let Mbar : Matrix (Fin k) (Fin k) ℝ := Qyᵀ * Ky
    let mcross : Fin k → ℝ := Qxᵀ.mulVec k0
    let mbar : Fin k → ℝ := Kyᵀ.mulVec q0 + Qyᵀ.mulVec k0
    let ccross : ℝ := dotProduct q0 k0
    have hScoreEq : ∀ bx by_ : Fin k → Bool,
        finalHeadScore hL M hLast (binSeq hS (bWindowComb bx by_)) n₀ i₀ =
          quadScoreForm Mcross Mbar mcross mbar ccross (boolToSign bx) (boolToSign by_) := by
      intro bx by_
      rw [finalHeadScore_def, RelPosHead.score_def, hXi₀ bx by_, hXn₀ bx by_]
      have hk_vec : hd.wK.mulVec ((ci + (Umat * Vy_i).mulVec (boolToSign by_)) +
          hd.posK (n₀.val - i₀.val)) = k0 + Ky.mulVec (boolToSign by_) := by
        have hcomm : (ci + (Umat * Vy_i).mulVec (boolToSign by_)) + hd.posK (n₀.val - i₀.val) =
            (ci + hd.posK (n₀.val - i₀.val)) + (Umat * Vy_i).mulVec (boolToSign by_) := by abel
        rw [hcomm, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      have hq_vec : hd.wQ.mulVec (cn + (Umat * Vx).mulVec (boolToSign bx) +
          (Umat * Vy_n).mulVec (boolToSign by_)) =
          q0 + Qx.mulVec (boolToSign bx) + Qy.mulVec (boolToSign by_) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      change dotProduct
          (hd.wK.mulVec ((ci + (Umat * Vy_i).mulVec (boolToSign by_)) + hd.posK (n₀.val - i₀.val)))
          (hd.wQ.mulVec (cn + (Umat * Vx).mulVec (boolToSign bx) +
            (Umat * Vy_n).mulVec (boolToSign by_))) = _
      rw [hk_vec, hq_vec, dotProduct_comm]
      set x := boolToSign bx
      set y := boolToSign by_
      have ht1 : dotProduct (Qx.mulVec x) (Ky.mulVec y) = dotProduct x (Mcross.mulVec y) := by
        rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      have ht2 : dotProduct (Qy.mulVec y) (Ky.mulVec y) = dotProduct y (Mbar.mulVec y) := by
        rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      have ht3 : dotProduct (Qx.mulVec x) k0 = dotProduct mcross x := by
        rw [mulVec_dotProduct_eq, dotProduct_comm]
      have ht4 : dotProduct q0 (Ky.mulVec y) + dotProduct (Qy.mulVec y) k0 =
          dotProduct mbar y := by
        rw [dotProduct_comm q0 (Ky.mulVec y), mulVec_dotProduct_eq, mulVec_dotProduct_eq,
          dotProduct_comm y _, dotProduct_comm y _, ← add_dotProduct]
      simp only [add_dotProduct, dotProduct_add, ht1, ht2, ht3, quadScoreForm_apply, ccross]
      linarith
    have hMcross_rank : Mcross.rank + 2 ≤ k := by
      have hfac : Mcross = Vxᵀ * ((hd.wQ * Umat)ᵀ * Ky) := by
        dsimp only [Mcross, Qx]
        rw [← Matrix.mul_assoc hd.wQ Umat Vx, Matrix.transpose_mul, Matrix.mul_assoc]
      have hr1 : Mcross.rank ≤ Vxᵀ.rank := hfac ▸ Matrix.rank_mul_le_left _ _
      have hr2 : Vxᵀ.rank ≤ R := Matrix.rank_le_width Vxᵀ
      omega
    rcases lemma_lowrank_exists Mcross Mbar mcross mbar ccross hMcross_rank with
      ⟨y, hyCube, x, hxCube, hxy_ne, hge⟩
    have hx_mem : x ∈ (signCubeFinset k : Set (Fin k → ℝ)) := (coe_signCubeFinset k).symm ▸ hxCube
    have hy_mem : y ∈ (signCubeFinset k : Set (Fin k → ℝ)) := (coe_signCubeFinset k).symm ▸ hyCube
    simp only [signCubeFinset_def, Finset.coe_map, Finset.coe_univ, Function.Embedding.coeFn_mk,
      Set.image_univ, Set.mem_range] at hx_mem hy_mem
    rcases hx_mem with ⟨bx, rfl⟩
    rcases hy_mem with ⟨by_, rfl⟩
    have hbx_ne : bx ≠ by_ := fun h ↦ hxy_ne (congr_arg boolToSign h)
    have hAgree : ∀ t : Fin T, (t.val + k ≤ n₀.val ∨ n₀.val < t.val) →
        binSeq hS (bWindowComb bx by_) t = binSeq hS (bWindowComb by_ by_) t := by
      intro t ht
      have hnotx : ¬ (k < t.val ∧ t.val ≤ 2 * k) := by
        have hn₀_eq : n₀.val = 2 * k := rfl
        omega
      by_cases hy : t.val < k <;> simp [binSeq_apply, bWindowComb, hy, hnotx]
    have hWinEval : ∀ (b₁ b₂ : Fin k → Bool) (j : Fin k),
        bWindowComb b₁ b₂ (⟨i₀.val - (j.val + 1), by omega⟩ : Fin T) = b₂ j ∧
          bWindowComb b₁ b₂ (⟨n₀.val - j.val, by omega⟩ : Fin T) = b₁ j := by
      intro b₁ b₂ j
      have hi₀_eq : i₀.val = k := rfl
      have hn₀_eq : n₀.val = 2 * k := rfl
      constructor
      · have h1 : k - (j.val + 1) < k := by omega
        have hm : k - 1 - (k - (j.val + 1)) < k := by omega
        have hj_eq : (⟨k - 1 - (k - (j.val + 1)), hm⟩ : Fin k) = j := by ext; simp only; omega
        simp [bWindowComb, hi₀_eq, h1, extendBool_of_lt b₂ hm, hj_eq]
      · have h1 : ¬ (2 * k - j.val < k) := by omega
        have h2 : k < 2 * k - j.val ∧ 2 * k - j.val ≤ 2 * k := by omega
        have hm : 2 * k - (2 * k - j.val) < k := by omega
        have hj_eq : (⟨2 * k - (2 * k - j.val), hm⟩ : Fin k) = j := by ext; simp only; omega
        simp [bWindowComb, hn₀_eq, h1, h2, extendBool_of_lt b₁ hm, hj_eq]
    have hMatch : HistoryMatches k (binSeq hS (bWindowComb by_ by_)) i₀ n₀ := by
      rw [historyMatches_iff]
      refine ⟨le_rfl, by change k ≤ 2 * k + 1; omega, fun j ↦ ?_⟩
      rcases hWinEval by_ by_ j with ⟨he1, he2⟩
      simp [binSeq_apply, he1, he2]
    have hNotMatch : ¬ HistoryMatches k (binSeq hS (bWindowComb bx by_)) i₀ n₀ := by
      rw [historyMatches_iff]
      rintro ⟨_, _, hall⟩
      apply hbx_ne
      ext j
      have hj := hall j
      rcases hWinEval bx by_ j with ⟨he1, he2⟩
      simp only [binSeq_apply, he1, he2] at hj
      cases hby : by_ j <;> cases hbx : bx j <;> simp [hby, hbx] at hj ⊢
    have hlt := hIH i₀ n₀ le_rfl (by change k + k ≤ 2 * k; omega)
      (binSeq hS (bWindowComb by_ by_)) (binSeq hS (bWindowComb bx by_))
      hAgree hMatch hNotMatch
    rw [hScoreEq bx by_, hScoreEq by_ by_] at hlt
    linarith
  exact ⟨hNotQuery, fun hG ↦ hNotQuery hG.toQuery⟩

/-- Exponential depth lower bound for single-head attention-only transformers (natural-number power
form): if `0 < L`, `2 ≤ S`, `2 * k + 1 ≤ T`, `M : AttentionOnlyTransformer S L d (fun _ ↦ 1)`
satisfies `SatisfiesPosOnlyAttn M T`, and `2 ^ (L - 1) + 2 ≤ k`, then layer `L` cannot realize a
$k$-th order induction head. -/
theorem theorem_lb_Llayer_pow {S L d k T : ℕ}
    (hL : 0 < L) (hS : 2 ≤ S) (hT : 2 * k + 1 ≤ T)
    (M : AttentionOnlyTransformer S L d (fun _ ↦ 1)) (hLast : Fin 1)
    (hPos : SatisfiesPosOnlyAttn M T) (hPow : 2 ^ (L - 1) + 2 ≤ k) :
    ¬ RealizesInductionHeadQuery hL M hLast k T ∧
      ¬ RealizesInductionHeadGlobal hL M hLast k T :=
  theorem_lb_general hL hS hT M hLast hPos (by simpa using hPow)

/-- Logarithmic depth lower bound for single-head attention-only transformers: if `0 < L`, `2 ≤ S`,
`3 ≤ k`, `2 * k + 1 ≤ T`, `M : AttentionOnlyTransformer S L d (fun _ ↦ 1)` satisfies
`SatisfiesPosOnlyAttn M T`, and `(L : ℝ) ≤ 1 + Real.logb 2 ((k : ℝ) - 2)`, then layer `L` cannot
realize a $k$-th order induction head. -/
theorem theorem_lb_Llayer {S L d k T : ℕ}
    (hL : 0 < L) (hS : 2 ≤ S) (hk : 3 ≤ k) (hT : 2 * k + 1 ≤ T)
    (M : AttentionOnlyTransformer S L d (fun _ ↦ 1)) (hLast : Fin 1)
    (hPos : SatisfiesPosOnlyAttn M T) (hLog : (L : ℝ) ≤ 1 + Real.logb 2 ((k : ℝ) - 2)) :
    ¬ RealizesInductionHeadQuery hL M hLast k T ∧
      ¬ RealizesInductionHeadGlobal hL M hLast k T := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hL_sub : ((L - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((k : ℝ) - 2) := by
    rw [Nat.cast_sub hL]; push_cast; linarith
  have hrpow : (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 2 :=
    (Real.le_logb_iff_rpow_le (by norm_num) hk_pos).mp hL_sub
  rw [Real.rpow_natCast] at hrpow
  have hcast : ((2 ^ (L - 1) + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
  exact theorem_lb_Llayer_pow hL hS hT M hLast hPos (Nat.cast_le.mp hcast)

/-- Linear head-count lower bound for $2$-layer attention-only transformers: if `2 ≤ S`,
`2 * k + 1 ≤ T`, `M : AttentionOnlyTransformer S 2 d H` satisfies `SatisfiesPosOnlyAttn M T`, and
`H 0 + 3 ≤ k`, then no head in the second layer can realize a $k$-th order induction head. -/
theorem theorem_lb_kheads {S d k T : ℕ} {H : Fin 2 → ℕ}
    (hS : 2 ≤ S) (hT : 2 * k + 1 ≤ T)
    (M : AttentionOnlyTransformer S 2 d H) (hLast : Fin (H 1))
    (hPos : SatisfiesPosOnlyAttn M T) (hHeads : H 0 + 3 ≤ k) :
    ¬ RealizesInductionHeadQuery Nat.zero_lt_two M hLast k T ∧
      ¬ RealizesInductionHeadGlobal Nat.zero_lt_two M hLast k T :=
  theorem_lb_general Nat.zero_lt_two hS hT M hLast hPos (by simpa [Fin.prod_univ_one] using hHeads)

/-! ### Joint Intended-Domain Non-Vacuity (`k = 2`, `L = 2`, `H = ![2, 1]`) -/

private def tokSign (s : Fin 2) : ℝ :=
  if s = 1 then 1 else -1

private lemma tokSign_mem (s : Fin 2) : tokSign s = 1 ∨ tokSign s = -1 := by
  fin_cases s <;> simp [tokSign]

private lemma abs_tokSign (s : Fin 2) : |tokSign s| = 1 := by
  rcases tokSign_mem s with h | h <;> simp [h]

private lemma tokSign_inj {s₁ s₂ : Fin 2} (h : tokSign s₁ = tokSign s₂) : s₁ = s₂ := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp [tokSign] at h ⊢ <;> norm_num at h

private lemma tokSign_mul_le_one (s₁ s₂ : Fin 2) : tokSign s₁ * tokSign s₂ ≤ 1 := by
  rcases tokSign_mem s₁ with h1 | h1 <;> rcases tokSign_mem s₂ with h2 | h2 <;> norm_num [h1, h2]

private lemma tokSign_mul_eq_neg_one_of_ne {s₁ s₂ : Fin 2} (hne : tokSign s₂ ≠ tokSign s₁) :
    tokSign s₁ * tokSign s₂ = -1 := by
  rcases tokSign_mem s₁ with h1 | h1 <;> rcases tokSign_mem s₂ with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · norm_num [h1, h2]
  · norm_num [h1, h2]
  · exact absurd (h2.trans h1.symm) hne

private lemma exp_neg_six_le : Real.exp (-6) ≤ 1 / 64 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h64 : (64 : ℝ) ≤ Real.exp 6 := by
    calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) h2 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h64

private lemma softmax_lag_approx {n target : Fin 5} (ht : target ∈ NeuralNetwork.causalMask 5 n)
    {lag : ℕ} (h_on : n.val - target.val = lag)
    (h_off : ∀ j ∈ NeuralNetwork.causalMask 5 n, j ≠ target → n.val - j.val ≠ lag)
    (v : Fin 5 → ℝ) (hv : ∀ j : Fin 5, |v j| ≤ 1) :
    |(∑ j ∈ NeuralNetwork.causalMask 5 n,
        (NeuralNetwork.causalMask 5 n).softmax
          (fun r ↦ if n.val - r.val = lag then (6 : ℝ) else 0) j * v j) - v target| ≤ 1 / 6 := by
  set s := NeuralNetwork.causalMask 5 n
  let g : Fin 5 → ℝ := fun r ↦ if n.val - r.val = lag then (6 : ℝ) else 0
  have hsum1 : ∑ j ∈ s, s.softmax g j = 1 :=
    Finset.sum_softmax (NeuralNetwork.causalMask_nonempty n) g
  have hdiff : (∑ j ∈ s, s.softmax g j * v j) - v target =
      ∑ j ∈ s.erase target, s.softmax g j * (v j - v target) := by
    calc (∑ j ∈ s, s.softmax g j * v j) - v target
        = (∑ j ∈ s, s.softmax g j * v j) - (∑ j ∈ s, s.softmax g j) * v target := by
            rw [hsum1, one_mul]
      _ = (∑ j ∈ s, s.softmax g j * v j) - ∑ j ∈ s, s.softmax g j * v target := by
            rw [Finset.sum_mul]
      _ = ∑ j ∈ s, s.softmax g j * (v j - v target) := by
            rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      _ = ∑ j ∈ s.erase target, s.softmax g j * (v j - v target) := by
            rw [← Finset.add_sum_erase s _ ht, sub_self, mul_zero, zero_add]
  rw [hdiff]
  have hoff_sm : ∀ j ∈ s.erase target, s.softmax g j ≤ Real.exp (-6) := fun j hj ↦ by
    rcases Finset.mem_erase.mp hj with ⟨hjne, hjs⟩
    rw [Finset.softmax_apply]
    have hgj : g j = 0 := by simp [g, h_off j hjs hjne]
    have hgt : g target = 6 := by simp [g, h_on]
    have hden_ge : Real.exp 6 ≤ ∑ r ∈ s, Real.exp (g r) :=
      hgt ▸ Finset.single_le_sum (fun r _ ↦ (Real.exp_pos _).le) ht
    rw [hgj, Real.exp_zero, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 6) hden_ge
  have hcard_le : ((s.erase target).card : ℝ) ≤ 4 := by
    have hlt : (s.erase target).card < 5 :=
      (Finset.card_erase_lt_of_mem ht).trans_le
        ((Finset.card_le_card (Finset.subset_univ s)).trans_eq (by simp))
    exact_mod_cast (by omega : (s.erase target).card ≤ 4)
  calc |∑ j ∈ s.erase target, s.softmax g j * (v j - v target)|
      ≤ ∑ j ∈ s.erase target, |s.softmax g j * (v j - v target)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s.erase target, Real.exp (-6) * 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg s g j)]
        have hvj : |v j - v target| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hv j, hv target])
        exact mul_le_mul (hoff_sm j hj) hvj (abs_nonneg _) (Real.exp_pos _).le
    _ = ((s.erase target).card : ℝ) * (Real.exp (-6) * 2) := by simp
    _ ≤ 4 * ((1 / 64 : ℝ) * 2) := by nlinarith [exp_neg_six_le, Real.exp_pos (-6)]
    _ ≤ 1 / 6 := by norm_num

/-- Joint intended-domain satisfiability at the sharp width threshold: for $S = 2$, $L = 2$,
$d = 4$, $H = (2, 1)$, $k = 2$, and $T = 5$ (where $H_0 = 2$ sits immediately above the
$H_0 + 3 \le k$ impossibility regime of `theorem_lb_kheads`), there exists a concrete
finite-temperature attention-only transformer `M` satisfying BOTH `SatisfiesPosOnlyAttn M 5` and
`RealizesInductionHeadQuery _ M 0 2 5`. -/
theorem exists_posOnlyAttn_realizesInductionHeadQuery :
    ∃ M : AttentionOnlyTransformer 2 2 4 ![2, 1],
      SatisfiesPosOnlyAttn M 5 ∧
        RealizesInductionHeadQuery Nat.zero_lt_two M ⟨0, by decide⟩ 2 5 := by
  let emb : Fin 2 → Fin 4 → ℝ := fun s ↦ ![(1 : ℝ), tokSign s, 0, 0]
  let wQ₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let wK₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let wV₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let hdLag (lag : ℕ) : RelPosHead 4 :=
    { wQ := wQ₀
      wK := wK₀
      wV := wV₀
      posK := fun r ↦ if r = lag then ![(0 : ℝ), 0, 6, 0] else 0
      posV := fun _ ↦ 0 }
  let blk₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]
  let blk₁ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]]
  let layer₀ : AttnOnlyLayer 4 2 :=
    AttnOnlyLayer.ofBlocks (fun h ↦ if h = 0 then hdLag 1 else hdLag 2)
      (fun h ↦ if h = 0 then blk₀ else blk₁)
  let hdLast : RelPosHead 4 :=
    { wQ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      wK := Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      wV := 0
      posK := fun _ ↦ 0
      posV := fun _ ↦ 0 }
  let layer₁ : AttnOnlyLayer 4 1 := AttnOnlyLayer.singleHead hdLast
  let M : AttentionOnlyTransformer 2 2 4 ![2, 1] :=
    { emb := emb
      layers := Fin.cases (motive := fun ℓ ↦ AttnOnlyLayer 4 (![2, 1] ℓ)) layer₀
        (Fin.cases (motive := fun i ↦ AttnOnlyLayer 4 (![2, 1] i.succ)) layer₁
          (fun i ↦ i.elim0))
      outLinear := { weight := 0, bias := 0 } }
  have hM1 : M.layers ⟨1, Nat.one_lt_two⟩ = layer₁ := rfl
  have hScoreLag : ∀ (lag : ℕ) (seq : Fin 5 → Fin 2) (n j : Fin 5),
      (hdLag lag).score (M.hiddenAt seq 0 (Nat.zero_le 2)) n j =
        if n.val - j.val = lag then (6 : ℝ) else 0 := by
    intro lag seq n j
    rw [RelPosHead.score_def]
    by_cases hlag : n.val - j.val = lag <;>
      simp [hdLag, wQ₀, wK₀, M, emb, hlag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hPos : SatisfiesPosOnlyAttn M 5 := by
    rw [satisfiesPosOnlyAttn_iff]
    intro ℓ hℓ
    have hℓ0 : ℓ = ⟨0, Nat.zero_lt_two⟩ := by ext; dsimp only; omega
    subst hℓ0
    change ∀ (h : Fin 2) (seq₁ seq₂ : Fin 5 → Fin 2) (n j : Fin 5),
      (layer₀.heads h).attnWeights (M.hiddenAt seq₁ 0 (Nat.zero_le 2)) n j =
        (layer₀.heads h).attnWeights (M.hiddenAt seq₂ 0 (Nat.zero_le 2)) n j
    intro h seq₁ seq₂ n j
    by_cases hij : j ∈ NeuralNetwork.causalMask 5 n
    · rw [RelPosHead.attnWeights_of_mem _ _ _ hij, RelPosHead.attnWeights_of_mem _ _ _ hij]
      congr 1
      ext r
      simp only [layer₀, AttnOnlyLayer.heads_ofBlocks]
      by_cases hh : h = 0 <;> simp only [hh, ↓reduceIte, hScoreLag]
    · simp [hij]
  refine ⟨M, hPos, ?_⟩
  rw [realizesInductionHeadQuery_def]
  intro i n hi hin seq seq' hAgree hMatch hNotMatch
  let μLag (lag : ℕ) (sq : Fin 5 → Fin 2) (m : Fin 5) : ℝ :=
    ∑ j ∈ NeuralNetwork.causalMask 5 m,
      (NeuralNetwork.causalMask 5 m).softmax
        (fun r ↦ if m.val - r.val = lag then (6 : ℝ) else 0) j * tokSign (sq j)
  have hHidden1 : ∀ (sq : Fin 5 → Fin 2) (hm : 1 ≤ 2) (m : Fin 5),
      M.hiddenAt sq 1 hm m =
        ![(1 : ℝ), tokSign (sq m), μLag 1 sq m, μLag 2 sq m] := by
    intro sq hm m
    rw [AttentionOnlyTransformer.hiddenAt_succ]
    change layer₀.eval (M.hiddenAt sq 0 (Nat.zero_le 2)) m = _
    rw [AttnOnlyLayer.eval_apply, AttnOnlyLayer.attnOut_eq_sum_wOBlock, Fin.sum_univ_two]
    have heval : ∀ (lag : ℕ),
        (hdLag lag).eval (M.hiddenAt sq 0 (Nat.zero_le 2)) m = ![(μLag lag sq m), 0, 0, 0] := by
      intro lag
      ext a
      rw [RelPosHead.eval_apply]
      have hcongr : ∀ j ∈ NeuralNetwork.causalMask 5 m,
          (hdLag lag).attnWeights (M.hiddenAt sq 0 (Nat.zero_le 2)) m j *
            ((hdLag lag).wV.mulVec
              (M.hiddenAt sq 0 (Nat.zero_le 2) j + (hdLag lag).posV (m.val - j.val))) a =
            (NeuralNetwork.causalMask 5 m).softmax
              (fun r ↦ if m.val - r.val = lag then (6 : ℝ) else 0) j *
              (if a = 0 then tokSign (sq j) else 0) := by
        intro j hj
        rw [RelPosHead.attnWeights_of_mem _ _ _ hj]
        simp only [hScoreLag lag sq m]
        congr 1
        fin_cases a <;> simp [hdLag, wV₀, M, emb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [Finset.sum_congr rfl hcongr]
      fin_cases a <;> simp [μLag]
    ext a
    simp only [layer₀, AttnOnlyLayer.wOBlock_ofBlocks, AttnOnlyLayer.heads_ofBlocks,
      Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), heval 1, heval 2]
    fin_cases a <;> simp [M, emb, blk₀, blk₁]
  have hXi_eq : M.hiddenAt seq' 1 (Nat.sub_le 2 1) i = M.hiddenAt seq 1 (Nat.sub_le 2 1) i :=
    M.hiddenAt_causal_congr 1 (Nat.sub_le 2 1) fun j hj ↦ hAgree j (Or.inl (by omega))
  have hScoreFormula : ∀ (sq : Fin 5 → Fin 2),
      M.hiddenAt sq 1 (Nat.sub_le 2 1) i = M.hiddenAt seq 1 (Nat.sub_le 2 1) i →
      finalHeadScore Nat.zero_lt_two M ⟨0, by decide⟩ sq n i =
        μLag 1 seq i * tokSign (sq n) + μLag 2 seq i * μLag 1 sq n := by
    intro sq hsq_i
    rw [finalHeadScore_def]
    have hHead1 :
        (M.layers ⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.one_pos⟩).heads ⟨0, by decide⟩ =
          hdLast := by
      rw [hM1]
      exact AttnOnlyLayer.heads_singleHead hdLast _
    rw [hHead1, RelPosHead.score_def]
    change dotProduct
        (hdLast.wK.mulVec (M.hiddenAt sq 1 (Nat.sub_le 2 1) i + hdLast.posK (n.val - i.val)))
        (hdLast.wQ.mulVec (M.hiddenAt sq 1 (Nat.sub_le 2 1) n)) = _
    rw [hsq_i, hHidden1 seq (Nat.sub_le 2 1) i, hHidden1 sq (Nat.sub_le 2 1) n]
    simp [hdLast, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  let i1 : Fin 5 := ⟨i.val - 1, by omega⟩
  let i2 : Fin 5 := ⟨i.val - 2, by omega⟩
  let n1 : Fin 5 := ⟨n.val - 1, by omega⟩
  have hk1 : |μLag 1 seq i - tokSign (seq i1)| ≤ 1 / 6 :=
    softmax_lag_approx (NeuralNetwork.mem_causalMask_iff.mpr (by dsimp only [i1]; omega))
      (by dsimp only [i1]; omega)
      (fun j hj hjne heq ↦ hjne (by
        have := NeuralNetwork.mem_causalMask_iff.mp hj; ext; dsimp only [i1]; omega))
      (fun j ↦ tokSign (seq j)) (fun _ ↦ (abs_tokSign _).le)
  have hk2 : |μLag 2 seq i - tokSign (seq i2)| ≤ 1 / 6 :=
    softmax_lag_approx (NeuralNetwork.mem_causalMask_iff.mpr (by dsimp only [i2]; omega))
      (by dsimp only [i2]; omega)
      (fun j hj hjne heq ↦ hjne (by
        have := NeuralNetwork.mem_causalMask_iff.mp hj; ext; dsimp only [i2]; omega))
      (fun j ↦ tokSign (seq j)) (fun _ ↦ (abs_tokSign _).le)
  have hq_seq : |μLag 1 seq n - tokSign (seq n1)| ≤ 1 / 6 :=
    softmax_lag_approx (NeuralNetwork.mem_causalMask_iff.mpr (by dsimp only [n1]; omega))
      (by dsimp only [n1]; omega)
      (fun j hj hjne heq ↦ hjne (by
        have := NeuralNetwork.mem_causalMask_iff.mp hj; ext; dsimp only [n1]; omega))
      (fun j ↦ tokSign (seq j)) (fun _ ↦ (abs_tokSign _).le)
  have hq_seq' : |μLag 1 seq' n - tokSign (seq' n1)| ≤ 1 / 6 :=
    softmax_lag_approx (NeuralNetwork.mem_causalMask_iff.mpr (by dsimp only [n1]; omega))
      (by dsimp only [n1]; omega)
      (fun j hj hjne heq ↦ hjne (by
        have := NeuralNetwork.mem_causalMask_iff.mp hj; ext; dsimp only [n1]; omega))
      (fun j ↦ tokSign (seq' j)) (fun _ ↦ (abs_tokSign _).le)
  rcases historyMatches_iff.mp hMatch with ⟨_, _, hMatchFn⟩
  have hseq_n : seq n = seq i1 := by
    convert (hMatchFn 0).symm using 2
  have hseq_n1 : seq n1 = seq i2 := by
    convert (hMatchFn 1).symm using 2
  have hne_pair : tokSign (seq' n) ≠ tokSign (seq i1) ∨
      tokSign (seq' n1) ≠ tokSign (seq i2) := by
    by_contra hBoth
    push Not at hBoth
    have hseq'_i1 : seq' i1 = seq i1 := hAgree i1 (Or.inl (by dsimp only [i1]; omega))
    have hseq'_i2 : seq' i2 = seq i2 := hAgree i2 (Or.inl (by dsimp only [i2]; omega))
    apply hNotMatch
    rw [historyMatches_iff]
    refine ⟨hi, by omega, fun j ↦ ?_⟩
    fin_cases j
    · have heq1 : (⟨i.val - (0 + 1), by omega⟩ : Fin 5) = i1 := by ext; simp [i1]
      have heq2 : (⟨n.val - 0, by omega⟩ : Fin 5) = n := by ext; simp
      rw [heq1, heq2, hseq'_i1, tokSign_inj hBoth.1]
    · have heq1 : (⟨i.val - (1 + 1), by omega⟩ : Fin 5) = i2 := by ext; simp [i2]
      have heq2 : (⟨n.val - 1, by omega⟩ : Fin 5) = n1 := by ext; simp [n1]
      rw [heq1, heq2, hseq'_i2, tokSign_inj hBoth.2]
  rw [hScoreFormula seq' hXi_eq, hScoreFormula seq rfl, hseq_n]
  rw [hseq_n1] at hq_seq
  rcases abs_le.mp hk1 with ⟨hk1_l, hk1_r⟩
  rcases abs_le.mp hk2 with ⟨hk2_l, hk2_r⟩
  rcases abs_le.mp hq_seq with ⟨hq_l, hq_r⟩
  rcases abs_le.mp hq_seq' with ⟨hq'_l, hq'_r⟩
  have hterm1_on : 5 / 6 ≤ μLag 1 seq i * tokSign (seq i1) := by
    rcases tokSign_mem (seq i1) with ha1 | ha1 <;> rw [ha1] at hk1_l hk1_r ⊢ <;> linarith
  have hterm2_on : 23 / 36 ≤ μLag 2 seq i * μLag 1 seq n := by
    rcases tokSign_mem (seq i2) with ha2 | ha2 <;> rw [ha2] at hk2_l hk2_r hq_l hq_r <;> nlinarith
  have hterm1_off : μLag 1 seq i * tokSign (seq' n) ≤
      tokSign (seq i1) * tokSign (seq' n) + 1 / 6 := by
    rcases tokSign_mem (seq i1) with ha1 | ha1 <;>
      rcases tokSign_mem (seq' n) with hb1 | hb1 <;>
      rw [ha1] at hk1_l hk1_r ⊢ <;> rw [hb1] <;> linarith
  have hterm2_off : μLag 2 seq i * μLag 1 seq' n ≤
      tokSign (seq i2) * tokSign (seq' n1) + 13 / 36 := by
    rcases tokSign_mem (seq i2) with ha2 | ha2 <;>
      rcases tokSign_mem (seq' n1) with hb2 | hb2 <;>
      rw [ha2] at hk2_l hk2_r ⊢ <;> rw [hb2] at hq'_l hq'_r ⊢ <;> nlinarith
  have hdot_nonpos : tokSign (seq i1) * tokSign (seq' n) +
      tokSign (seq i2) * tokSign (seq' n1) ≤ 0 := by
    rcases hne_pair with hne1 | hne2
    · linarith [tokSign_mul_eq_neg_one_of_ne hne1, tokSign_mul_le_one (seq i2) (seq' n1)]
    · linarith [tokSign_mul_le_one (seq i1) (seq' n), tokSign_mul_eq_neg_one_of_ne hne2]
  linarith

end Papers.arxiv_2407_17686
