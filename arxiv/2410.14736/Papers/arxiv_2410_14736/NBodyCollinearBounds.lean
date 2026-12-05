module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics II. N-Body Central Configurations", arXiv:2410.14736 (v1),
   https://arxiv.org/abs/2410.14736v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14736.CentralCharacterization
public import Papers.arxiv_2410_14736.ThreeBodyCollinear

import PaperLib.Dynamics.Hamiltonian.CentralConfiguration
import Mathlib.Analysis.Real.Sqrt

/-!
# N-Body Collinear Central Configurations and Geometric Bounds

Formalizes the $N$-body collinear pair-space equations and geometric bounds on line length and
inner spacing from Section 5 (`lines 340–600`) of Alon Drory, *Pair Space in Classical Mechanics
II. N-Body Central Configurations* (`arXiv:2410.14736v1`) under standard Lean axioms:

- **Collinear ratios and sequential ordering**: `collinearRatio` ($a^{m,n}_{i,j}$),
  `pairPos_eq_collinearRatio_smul`, antisymmetry,
  multiplicativity, triangle identity, and strict
  positivity/monotonicity under `IsSequentialCollinear`.
- **Collinear force factor and equations of motion**: `collinearTripleFactor`
  ($h^{m,n}_{i,j,k}$), `pairNewtonianForceTriple_eq_collinearTripleFactor_smul`,
  permutation equivariance `collinearTripleFactor_perm`, constraint-force identity, pair-space
  equations, and central-configuration ratio
  equations `collinearRatio_eq_of_isCentralConfig` and
  `collinearRatio_zero_one_eq_of_isCentralConfig`.
- **Section 5.1 (Line-length collapse and lower bounds)**: `lineLength`, `m3star`,
  `lineLength_eq_one_add_mul`, `collinearEndFn` ($E_N$,, `collinearEndFn_eq_of_isCentralConfig`,
  `strictAntiOn_one_add_inv_sq_sub`, `collinearTripleFactor_zero_one_gt_of_lt`,
  `eulerCollinearFn_m3star_nonneg_at_beta`, `betaStar_le_collinearRatio`, and
  `nBodyCollinear_length_bound_one`–`three`.
- **Section 5.2 (Contraction onto body 3 and upper bounds)**: `collinearInnerFn` ($E_3$),
  `collinearInnerFn_eq_of_isCentralConfig`,
  `collinearTripleFactor_zero_one_le_of_ge`,
  `eulerCollinearFn_m3star_nonpos_at_alpha`, `collinearRatio_le_alphaStar`, and
  `nBodyCollinear_alpha_bound_one`–`three`.
- **Non-vacuity**: `exists_isSequentialCollinear_isCentralConfig` and
  `nBodyCollinear_fin_four_nonvacuity` via lifting Moulton's 1D existence theorem onto the
  $x$-axis in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`):
- Sec. 5 (`lines 314–396`): `\label{aijmn}` (`collinearRatio`), `\label{defh}`
  (`collinearTripleFactor`, `collinearTripleFactor_perm`), `\label{motionqmn}`–`\label{collinE}`.
- Sec. 5.1 (`\label{subsec:col_length}`, lines 388–502): `\label{length}` (`lineLength`,
  `lineLength_eq_one_add_mul`), `\label{ENdef}`–`\label{ENeq}` (`collinearEndFn`),
  `\label{m3star}` (`m3star`), and the
  three lower bounds `nBodyCollinear_length_bound_one`–`three`.
- Sec. 5.2 (`\label{subsec:col_bounds}`, lines 503–600): `\label{E3def}`–`\label{E3eq}`
  (`collinearInnerFn`), and the three
  upper bounds `nBodyCollinear_alpha_bound_one`–`three`.
-/

public section

namespace Papers.arxiv_2410_14736

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Collinear ratios and sequential ordering -/

section CollinearRatios

variable {N : ℕ}

/-- Collinear pair ratio $a^{m,n}_{i,j} = \langle \bm{q}_{ij}, \bm{q}_{mn} \rangle /
\|\bm{q}_{mn}\|^2$, agreeing with the scalar factor $\bm{q}_{ij} =
a^{m,n}_{i,j} \bm{q}_{mn}$ whenever the configuration is collinear and $\bm{r}_m \ne \bm{r}_n$.
-/
noncomputable def collinearRatio (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j : Fin N) : ℝ :=
  ⟪pairPos r i j, pairPos r m n⟫ / ‖pairPos r m n‖ ^ 2

lemma collinearRatio_def (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j : Fin N) :
    collinearRatio r m n i j = ⟪pairPos r i j, pairPos r m n⟫ / ‖pairPos r m n‖ ^ 2 := by
  rfl

@[simp, grind =]
lemma collinearRatio_apply (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j : Fin N) :
    collinearRatio r m n i j = ⟪r i - r j, r m - r n⟫ / ‖r m - r n‖ ^ 2 := by
  simp only [collinearRatio_def, pairPos_apply]

lemma collinearRatio_self_right (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i : Fin N) :
    collinearRatio r m n i i = 0 := by
  simp only [collinearRatio_def, pairPos_self, inner_zero_left, zero_div]

lemma collinearRatio_self_left (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m i j : Fin N) :
    collinearRatio r m m i j = 0 := by
  simp only [collinearRatio_def, pairPos_self, inner_zero_right, zero_div]

lemma collinearRatio_self {r : Fin N → EuclideanSpace ℝ (Fin 3)} {m n : Fin N}
    (hmn : r m ≠ r n) : collinearRatio r m n m n = 1 := by
  have hq : ‖pairPos r m n‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by rw [pairPos_apply]; exact sub_ne_zero.mpr hmn)
  rw [collinearRatio_def, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hq)]

/-- Equation (`\ref{aijmn:a}`), right swap: $a^{m,n}_{i,j} = -a^{m,n}_{j,i}$. -/
theorem collinearRatio_swap_right (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j : Fin N) :
    collinearRatio r m n i j = -collinearRatio r m n j i := by
  rw [collinearRatio_def, collinearRatio_def, pairPos_swap r j i, inner_neg_left, neg_div]

/-- Equation (`\ref{aijmn:a}`), left swap: $a^{m,n}_{i,j} = -a^{n,m}_{i,j}$. -/
theorem collinearRatio_swap_left (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j : Fin N) :
    collinearRatio r m n i j = -collinearRatio r n m i j := by
  rw [collinearRatio_def, collinearRatio_def, pairPos_swap r n m, inner_neg_right, norm_neg,
    neg_div]

/-- Equation (`\ref{aijmn:c}`), triangle relation:
$a^{m,n}_{i,j} + a^{m,n}_{j,k} + a^{m,n}_{k,i} = 0$. -/
theorem collinearRatio_triangle (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n i j k : Fin N) :
    collinearRatio r m n i j + collinearRatio r m n j k + collinearRatio r m n k i = 0 := by
  simp only [collinearRatio_def, ← add_div, ← inner_add_left, pairPos_triangle,
    inner_zero_left, zero_div]

private lemma collinear_exists_pair_dir {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcol : Collinear ℝ (Set.range r)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∀ i j : Fin N, ∃ c : ℝ, pairPos r i j = c • v := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range r)).mp hcol
  refine ⟨v, fun i j ↦ ?_⟩
  obtain ⟨ci, hci⟩ := hv (r i) (Set.mem_range_self i)
  obtain ⟨cj, hcj⟩ := hv (r j) (Set.mem_range_self j)
  refine ⟨ci - cj, ?_⟩
  rw [pairPos_apply, hci, hcj, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]

/-- In a collinear configuration with $\bm{r}_m \ne \bm{r}_n$, every pair vector satisfies
$\bm{q}_{ij} = a^{m,n}_{i,j} \bm{q}_{mn}$. -/
theorem pairPos_eq_collinearRatio_smul {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcol : Collinear ℝ (Set.range r)) {m n : Fin N} (hmn : r m ≠ r n) (i j : Fin N) :
    pairPos r i j = collinearRatio r m n i j • pairPos r m n := by
  obtain ⟨v, hv⟩ := collinear_exists_pair_dir hcol
  obtain ⟨cmn, hcmn⟩ := hv m n
  obtain ⟨cij, hcij⟩ := hv i j
  have hqmn : pairPos r m n ≠ 0 := by rw [pairPos_apply]; exact sub_ne_zero.mpr hmn
  have hcmn_ne : cmn ≠ 0 := fun h0 ↦ hqmn (by rwa [h0, zero_smul] at hcmn)
  have hq : pairPos r i j = (cij / cmn) • pairPos r m n := by
    rw [hcij, hcmn, smul_smul, div_mul_cancel₀ _ hcmn_ne]
  have ha : collinearRatio r m n i j = cij / cmn := by
    rw [collinearRatio_def, hq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hqmn))]
  rw [ha, ← hq]

/-- Equation (`\ref{aijmn:b}`): $a^{m,n}_{p,q} a^{p,q}_{i,j} = a^{m,n}_{i,j}$ whenever all bodies
are collinear and $\bm{r}_p \ne \bm{r}_q$. -/
theorem collinearRatio_mul {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcol : Collinear ℝ (Set.range r)) (m n : Fin N) {p q : Fin N} (hpq : r p ≠ r q)
    (i j : Fin N) :
    collinearRatio r m n p q * collinearRatio r p q i j = collinearRatio r m n i j := by
  have hq := pairPos_eq_collinearRatio_smul hcol hpq i j
  have h1 : collinearRatio r m n i j =
      collinearRatio r p q i j * collinearRatio r m n p q := by
    nth_rw 1 [collinearRatio_def]
    rw [hq, real_inner_smul_left, mul_div_assoc, ← collinearRatio_def]
  rw [h1, mul_comm]

/-- Nonvanishing of collinear ratios for distinct indices in a collision-free collinear
configuration. -/
theorem collinearRatio_ne_zero {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcol : Collinear ℝ (Set.range r)) (hr : Dynamics.IsCollisionFree r) {m n i j : Fin N}
    (hmn : m ≠ n) (hij : i ≠ j) :
    collinearRatio r m n i j ≠ 0 := by
  intro ha
  have hq := pairPos_eq_collinearRatio_smul hcol (hr.ne hmn) i j
  rw [ha, zero_smul] at hq
  exact pairPos_ne_zero_of_isCollisionFree hr hij hq

private lemma isSequentialCollinear_coords {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) :
    ∃ c : Fin N → ℝ, StrictMono c ∧
      (∀ i j : Fin N, ‖pairPos r i j‖ = |c i - c j|) ∧
      (∀ m n i j : Fin N, m ≠ n → collinearRatio r m n i j = (c i - c j) / (c m - c n)) := by
  obtain ⟨u, c, hu, hc, hpair⟩ := hr.exists_pairPos_eq
  refine ⟨c, hc, fun i j ↦ ?_, fun m n i j hmn ↦ ?_⟩
  · rw [hpair i j, norm_smul, hu, mul_one, Real.norm_eq_abs]
  · have hcmn : c m - c n ≠ 0 := sub_ne_zero.mpr (hc.injective.ne hmn)
    rw [collinearRatio_def, hpair i j, hpair m n, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp [hcmn]

/-- Under `IsSequentialCollinear`, $a^{m,n}_{i,j} > 0$ whenever $(m, n)$ and $(i, j)$ have the
same order orientation (`line 343`). -/
theorem collinearRatio_pos_of_same_order {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) {m n i j : Fin N}
    (hord : (i < j ∧ m < n) ∨ (j < i ∧ n < m)) :
    0 < collinearRatio r m n i j := by
  obtain ⟨c, hc, _, hratio⟩ := isSequentialCollinear_coords hr
  rcases hord with ⟨hij, hmn⟩ | ⟨hji, hnm⟩
  · rw [hratio m n i j hmn.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (hc hij)) (sub_neg.mpr (hc hmn))
  · rw [hratio m n i j hnm.ne']
    exact div_pos (sub_pos.mpr (hc hji)) (sub_pos.mpr (hc hnm))

/-- Under `IsSequentialCollinear` with $N \ge 2$, $a^{0,1}_{i,j} > 0$ for all $i < j$. -/
theorem collinearRatio_zero_one_pos (hN : 2 ≤ N) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) {i j : Fin N} (hij : i < j) :
    0 < collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ i j :=
  collinearRatio_pos_of_same_order hr (Or.inl ⟨hij, by simp [Fin.lt_def]⟩)

/-- Under `IsSequentialCollinear` with $N \ge 2$, for $i \le j$,
$a^{0,1}_{i,j} = \|\bm{q}_{ij}\| / \|\bm{q}_{01}\|$. -/
theorem collinearRatio_zero_one_eq_norm_div (hN : 2 ≤ N) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) {i j : Fin N} (hij : i ≤ j) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ i j =
      ‖pairPos r i j‖ / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ := by
  obtain ⟨c, hc, hnorm, hratio⟩ := isSequentialCollinear_coords hr
  have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  rw [hratio _ _ i j h01.ne, hnorm i j, hnorm ⟨0, by omega⟩ ⟨1, by omega⟩,
    abs_of_nonpos (sub_nonpos.mpr (hc.monotone hij)), abs_of_neg (sub_neg.mpr (hc h01))]
  exact (neg_div_neg_eq _ _).symm

/-- Sequential distance monotonicity: under `IsSequentialCollinear`, $k < l$ implies
$\|\bm{q}_{0k}\| < \|\bm{q}_{0l}\|$. -/
theorem norm_pairPos_zero_lt_of_lt (hN : 1 ≤ N) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) {k l : Fin N} (hkl : k < l) :
    ‖pairPos r ⟨0, hN⟩ k‖ < ‖pairPos r ⟨0, hN⟩ l‖ := by
  obtain ⟨c, hc, hnorm, _⟩ := isSequentialCollinear_coords hr
  have h0k : (⟨0, hN⟩ : Fin N) ≤ k := Nat.zero_le _
  have h0l : (⟨0, hN⟩ : Fin N) ≤ l := Nat.zero_le _
  rw [hnorm ⟨0, hN⟩ k, hnorm ⟨0, hN⟩ l, abs_of_nonpos (sub_nonpos.mpr (hc.monotone h0k)),
    abs_of_nonpos (sub_nonpos.mpr (hc.monotone h0l))]
  linarith [hc hkl]

/-- Sequential ratio monotonicity: under `IsSequentialCollinear` with $N \ge 2$, $k < l$ implies
$a^{0,1}_{1,k} < a^{0,1}_{1,l}$. -/
theorem collinearRatio_zero_one_lt_of_lt (hN : 2 ≤ N) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) {k l : Fin N} (hkl : k < l) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ k <
      collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ l := by
  obtain ⟨c, hc, _, hratio⟩ := isSequentialCollinear_coords hr
  have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  rw [hratio _ _ _ k h01.ne, hratio _ _ _ l h01.ne]
  have hd : 0 < c ⟨1, by omega⟩ - c ⟨0, by omega⟩ := sub_pos.mpr (hc h01)
  have hlt : c k - c ⟨1, by omega⟩ < c l - c ⟨1, by omega⟩ := sub_lt_sub_right (hc hkl) _
  rw [show (c ⟨1, by omega⟩ - c k) / (c ⟨0, by omega⟩ - c ⟨1, by omega⟩) =
      (c k - c ⟨1, by omega⟩) / (c ⟨1, by omega⟩ - c ⟨0, by omega⟩) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub],
    show (c ⟨1, by omega⟩ - c l) / (c ⟨0, by omega⟩ - c ⟨1, by omega⟩) =
      (c l - c ⟨1, by omega⟩) / (c ⟨1, by omega⟩ - c ⟨0, by omega⟩) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  exact div_lt_div_of_pos_right hlt hd

end CollinearRatios

/-! ### Collinear force factor, equations of motion, and central-configuration identities -/

section CollinearForceFactor

variable {N : ℕ}

/-- Collinear force factor:
$h^{m,n}_{i,j,k} = \frac{a^{m,n}_{i,j}}{|a^{m,n}_{i,j}|^3} +
\frac{a^{m,n}_{j,k}}{|a^{m,n}_{j,k}|^3} + \frac{a^{m,n}_{k,i}}{|a^{m,n}_{k,i}|^3}$. -/
noncomputable def collinearTripleFactor (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (m n i j k : Fin N) : ℝ :=
  let a := collinearRatio r m n
  a i j / |a i j| ^ 3 + a j k / |a j k| ^ 3 + a k i / |a k i| ^ 3

lemma collinearTripleFactor_def (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (m n i j k : Fin N) :
    collinearTripleFactor r m n i j k =
      let a := collinearRatio r m n
      a i j / |a i j| ^ 3 + a j k / |a j k| ^ 3 + a k i / |a k i| ^ 3 := by rfl

@[grind =]
lemma collinearTripleFactor_apply (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (m n i j k : Fin N) :
    collinearTripleFactor r m n i j k =
      collinearRatio r m n i j / |collinearRatio r m n i j| ^ 3 +
        collinearRatio r m n j k / |collinearRatio r m n j k| ^ 3 +
        collinearRatio r m n k i / |collinearRatio r m n k i| ^ 3 := by rfl

theorem collinearTripleFactor_cyclic (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (m n i j k : Fin N) :
    collinearTripleFactor r m n j k i = collinearTripleFactor r m n i j k := by
  simp only [collinearTripleFactor_def]
  ring

theorem collinearTripleFactor_swap_left (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (m n i j k : Fin N) :
    collinearTripleFactor r m n j i k = -collinearTripleFactor r m n i j k := by
  simp only [collinearTripleFactor_def]
  rw [collinearRatio_swap_right r m n j i, collinearRatio_swap_right r m n i k,
    collinearRatio_swap_right r m n k j, abs_neg, abs_neg, abs_neg]
  ring

/-- Permutation sign rule (`line 359`):
$h^{m,n}_{\sigma(i),\sigma(j),\sigma(k)} = \mathrm{sgn}(\sigma) h^{m,n}_{i,j,k}$ for all
`σ : Equiv.Perm (Fin 3)`. -/
theorem collinearTripleFactor_perm (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m n : Fin N)
    (idx : Fin 3 → Fin N) (σ : Equiv.Perm (Fin 3)) :
    collinearTripleFactor r m n (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) =
      (Equiv.Perm.sign σ : ℝ) * collinearTripleFactor r m n (idx 0) (idx 1) (idx 2) := by
  have hperm_cases : ∀ τ : Equiv.Perm (Fin 3),
      (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨
      (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨
      (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) := by
    intro τ
    revert τ
    decide
  rcases hperm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hσ : σ = 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0 | 1 => h1 | 2 => h2
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_one]
    norm_num
  · have hσ : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide) | 1 => h1.trans (by decide) | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), collinearTripleFactor_cyclic]
    norm_num
  · have hσ : σ = Equiv.swap 1 2 * Equiv.swap 0 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide) | 1 => h1.trans (by decide) | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), ← collinearTripleFactor_cyclic]
    norm_num
  · have hσ : σ = Equiv.swap 0 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide) | 1 => h1.trans (by decide) | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), collinearTripleFactor_swap_left]
    norm_num
  · have hσ : σ = Equiv.swap 0 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide) | 1 => h1.trans (by decide) | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), ← collinearTripleFactor_cyclic,
      collinearTripleFactor_swap_left]
    norm_num
  · have hσ : σ = Equiv.swap 1 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide) | 1 => h1.trans (by decide) | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), collinearTripleFactor_cyclic,
      collinearTripleFactor_swap_left]
    norm_num

private lemma inv_norm_cube_smul_pairPos_eq {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcol : Collinear ℝ (Set.range r)) {m n : Fin N} (hmn : r m ≠ r n) (p q : Fin N) :
    (1 / ‖pairPos r p q‖ ^ 3) • pairPos r p q =
      ((collinearRatio r m n p q / |collinearRatio r m n p q| ^ 3) /
        ‖pairPos r m n‖ ^ 3) • pairPos r m n := by
  have hq := pairPos_eq_collinearRatio_smul hcol hmn p q
  by_cases ha : collinearRatio r m n p q = 0
  · rw [hq, ha, zero_smul, norm_zero]
    simp
  · have hqmn : ‖pairPos r m n‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (by rw [pairPos_apply]; exact sub_ne_zero.mpr hmn)
    have hnorm : ‖pairPos r p q‖ = |collinearRatio r m n p q| * ‖pairPos r m n‖ := by
      rw [hq, norm_smul, Real.norm_eq_abs]
    rw [hnorm, hq, smul_smul]
    congr 1
    have habs : |collinearRatio r m n p q| ≠ 0 := abs_ne_zero.mpr ha
    field_simp [habs, hqmn]

/-- Equation (`\ref{defh:a}`): in any collinear configuration with $\bm{r}_m \ne \bm{r}_n$,
$\bm{F}_{ijk} = h^{m,n}_{i,j,k} \frac{G M}{q_{mn}^3} \bm{q}_{mn}$. -/
theorem pairNewtonianForceTriple_eq_collinearTripleFactor_smul (G M : ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r)) {m n : Fin N}
    (hmn : r m ≠ r n) (i j k : Fin N) :
    pairNewtonianForceTriple G M (pairPos r) i j k =
      (collinearTripleFactor r m n i j k * (G * M / ‖pairPos r m n‖ ^ 3)) •
        pairPos r m n := by
  rw [pairNewtonianForceTriple_apply, inv_norm_cube_smul_pairPos_eq hcol hmn i j,
    inv_norm_cube_smul_pairPos_eq hcol hmn j k, inv_norm_cube_smul_pairPos_eq hcol hmn k i,
    ← add_smul, ← add_smul, smul_smul, collinearTripleFactor_def]
  congr 1
  ring

/-- Constraint force identity (`line 364`):
$\frac{1}{\mu_{ij}} \bm{J}_{ij} = \left[\sum_{k \ne i,j} m_k h^{m,n}_{i,j,k}\right]
\frac{G}{q_{mn}^3} \bm{q}_{mn}$. -/
theorem inv_pairMass_smul_pairConstraintForce_eq_collinearTripleFactor_smul (G : ℝ)
    {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r)) {m' n' : Fin N}
    (hm'n' : r m' ≠ r n') (i j : Fin N) :
    (pairMass m i j)⁻¹ • pairConstraintForce G m r i j =
      ((∑ k ∈ (Finset.univ.erase i).erase j, m k * collinearTripleFactor r m' n' i j k) *
        (G / ‖pairPos r m' n'‖ ^ 3)) • pairPos r m' n' := by
  rw [inv_pairMass_smul_pairConstraintForce G hm hM]
  have hterm : ∀ k ∈ (Finset.univ.erase i).erase j,
      (m k / Dynamics.totalMass m) •
        pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k =
      ((m k * collinearTripleFactor r m' n' i j k) * (G / ‖pairPos r m' n'‖ ^ 3)) •
        pairPos r m' n' := fun k _ ↦ by
    rw [pairNewtonianForceTriple_eq_collinearTripleFactor_smul G (Dynamics.totalMass m) hcol hm'n',
      smul_smul]
    congr 1
    field_simp [hM]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_mul]

/-- Equation (`\ref{motionqmn}`), `HasDerivAt` form, at a collinear instant `t ∈ I` along a
Newtonian solution. -/
theorem hasDerivAt_deriv_pairPos_collinear_self {G : ℝ} {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    (hcol : Collinear ℝ (Set.range (r t))) {m' n' : Fin N} (hm'n' : m' ≠ n') :
    HasDerivAt (fun s ↦ deriv (fun u ↦ pairPos (r u) m' n') s)
      (-(((Dynamics.totalMass m -
          ∑ k ∈ (Finset.univ.erase m').erase n',
            m k * collinearTripleFactor (r t) m' n' m' n' k) *
          (G / ‖pairPos (r t) m' n'‖ ^ 3)) • pairPos (r t) m' n')) t := by
  have hr_ne : r t m' ≠ r t n' := (hsol.isCollisionFree ht).ne hm'n'
  have hpair := (isNewtonianSolutionWithGOn_iff_pairMotion hm hM hI).mp hsol t ht
  have hd := hpair.2.2.2 m' n'
  rw [inv_pairMass_smul_pairConstraintForce_eq_collinearTripleFactor_smul G hm hM hcol hr_ne]
    at hd
  refine hd.congr_deriv ?_
  simp only [← neg_smul, ← add_smul]
  congr 1
  ring

/-- Equation (`\ref{motionqmn}`): $\ddot{\bm{q}}_{mn} + \left[M - \sum_{k \ne m, n} m_k
h^{m,n}_{m,n,k}\right]\frac{G}{q_{mn}^3}\bm{q}_{mn} = 0$. -/
theorem pairPos_secondDeriv_collinear_self {G : ℝ} {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    (hcol : Collinear ℝ (Set.range (r t))) {m' n' : Fin N} (hm'n' : m' ≠ n') :
    deriv (fun s ↦ deriv (fun u ↦ pairPos (r u) m' n') s) t +
      ((Dynamics.totalMass m -
          ∑ k ∈ (Finset.univ.erase m').erase n',
            m k * collinearTripleFactor (r t) m' n' m' n' k) *
        (G / ‖pairPos (r t) m' n'‖ ^ 3)) • pairPos (r t) m' n' = 0 := by
  rw [(hasDerivAt_deriv_pairPos_collinear_self hm hM hI hsol ht hcol hm'n').deriv, neg_add_cancel]

/-- Instantaneous collinear acceleration formula for an arbitrary pair $(i, j)$ at a collinear
time `t ∈ I` along a Newtonian solution. -/
theorem hasDerivAt_deriv_pairPos_collinear_other {G : ℝ} {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    (hcol : Collinear ℝ (Set.range (r t))) {m' n' : Fin N} (hm'n' : m' ≠ n') (i j : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s)
      (-(((Dynamics.totalMass m * collinearRatio (r t) m' n' i j /
            |collinearRatio (r t) m' n' i j| ^ 3 -
          ∑ s ∈ (Finset.univ.erase i).erase j,
            m s * collinearTripleFactor (r t) m' n' i j s) *
          (G / ‖pairPos (r t) m' n'‖ ^ 3)) • pairPos (r t) m' n')) t := by
  have hr_ne : r t m' ≠ r t n' := (hsol.isCollisionFree ht).ne hm'n'
  have hpair := (isNewtonianSolutionWithGOn_iff_pairMotion hm hM hI).mp hsol t ht
  have hd := hpair.2.2.2 i j
  rw [inv_pairMass_smul_pairConstraintForce_eq_collinearTripleFactor_smul G hm hM hcol hr_ne]
    at hd
  refine hd.congr_deriv ?_
  have hterm : -((G * Dynamics.totalMass m / ‖pairPos (r t) i j‖ ^ 3) • pairPos (r t) i j) =
      -((G * Dynamics.totalMass m) •
        ((1 / ‖pairPos (r t) i j‖ ^ 3) • pairPos (r t) i j)) := by
    rw [smul_smul, mul_one_div]
  rw [hterm, inv_norm_cube_smul_pairPos_eq hcol hr_ne i j, smul_smul]
  simp only [← neg_smul, ← add_smul]
  congr 1
  ring

/-- Equation (`\ref{motionqij}`): at a collinear central-configuration instant `t ∈ I`,
$\ddot{\bm{q}}_{ij}(t) = a^{m,n}_{i,j}\ddot{\bm{q}}_{mn}(t)$, yielding
$a^{m,n}_{i,j} \ddot{\bm{q}}_{mn} + \left[\frac{M a^{m,n}_{i,j}}{|a^{m,n}_{i,j}|^3} -
\sum_{s \ne i,j} m_s h^{m,n}_{i,j,s}\right]\frac{G}{q_{mn}^3}\bm{q}_{mn} = 0$. -/
theorem pairPos_secondDeriv_collinear_other_isCentralConfig {G : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    (hcol : Collinear ℝ (Set.range (r t))) (hcc : Dynamics.IsCentralConfig m (r t))
    {m' n' : Fin N} (hm'n' : m' ≠ n') (i j : Fin N) :
    collinearRatio (r t) m' n' i j •
        deriv (fun s ↦ deriv (fun u ↦ pairPos (r u) m' n') s) t +
      ((Dynamics.totalMass m * collinearRatio (r t) m' n' i j /
            |collinearRatio (r t) m' n' i j| ^ 3 -
          ∑ s ∈ (Finset.univ.erase i).erase j,
            m s * collinearTripleFactor (r t) m' n' i j s) *
          (G / ‖pairPos (r t) m' n'‖ ^ 3)) • pairPos (r t) m' n' = 0 := by
  obtain ⟨lam, hlam⟩ := Dynamics.isCentralConfig_iff.mp hcc
  have h1 := (hasDerivAt_deriv_pairPos_of_isCentralConfigWith hI hsol ht hlam m' n').deriv
  have h2 := (hasDerivAt_deriv_pairPos_of_isCentralConfigWith hI hsol ht hlam i j).deriv
  have hd_other := (hasDerivAt_deriv_pairPos_collinear_other hm hM hI hsol ht hcol hm'n' i j).deriv
  have hq : pairPos (r t) i j = collinearRatio (r t) m' n' i j • pairPos (r t) m' n' :=
    pairPos_eq_collinearRatio_smul hcol ((hsol.isCollisionFree ht).ne hm'n') i j
  have heq : collinearRatio (r t) m' n' i j •
      deriv (fun s ↦ deriv (fun u ↦ pairPos (r u) m' n') s) t =
      deriv (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s) t := by
    rw [h1, h2, hq]
    module
  rw [heq, hd_other, neg_add_cancel]

/-- Equation (`\ref{collinear}`, line 381): for any collinear central configuration of positive
masses with $m' \ne n'$ and $i \ne j$,
$M a^{m',n'}_{i,j} / |a^{m',n'}_{i,j}|^3 - \sum_{s \ne i,j} m_s h^{m',n'}_{i,j,s} =
a^{m',n'}_{i,j}(M - \sum_{k \ne m',n'} m_k h^{m',n'}_{m',n',k})$. -/
theorem collinearRatio_eq_of_isCentralConfig {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r))
    (hcc : Dynamics.IsCentralConfig m r) {m' n' i j : Fin N} (hm'n' : m' ≠ n') (hij : i ≠ j) :
    let a := collinearRatio r m' n' i j
    let h := collinearTripleFactor r m' n'
    Dynamics.totalMass m * a / |a| ^ 3 -
        ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s =
      a * (Dynamics.totalMass m -
        ∑ k ∈ (Finset.univ.erase m').erase n', m k * h m' n' k) := by
  intro a h
  obtain ⟨lam, hlam⟩ := Dynamics.isCentralConfig_iff.mp hcc
  have hm0 : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (Fin.pos m') hm
  have hcf : Dynamics.IsCollisionFree r := hlam.isCollisionFree
  have hr_ne : r m' ≠ r n' := hcf.ne hm'n'
  have hqmn_ne : pairPos r m' n' ≠ 0 := pairPos_ne_zero_of_isCollisionFree hcf hm'n'
  have hqmn_norm : ‖pairPos r m' n'‖ ≠ 0 := norm_ne_zero_iff.mpr hqmn_ne
  have ha0 : a ≠ 0 := collinearRatio_ne_zero hcol hcf hm'n' hij
  have hgrad_diff : ∀ p q : Fin N,
      Dynamics.newtonianGrad m r p - Dynamics.newtonianGrad m r q = -(lam • pairPos r p q) := by
    intro p q
    rw [hlam.newtonianGrad_eq p, hlam.newtonianGrad_eq q, pairPos_apply]
    module
  have hmotion_mn := newtonianGrad_sub_eq_pairMotion 1 hm0 hM r m' n'
  rw [one_smul, hgrad_diff m' n',
    inv_pairMass_smul_pairConstraintForce_eq_collinearTripleFactor_smul 1 hm0 hM hcol hr_ne m' n']
    at hmotion_mn
  have hlam_mn : (lam - (Dynamics.totalMass m -
      ∑ k ∈ (Finset.univ.erase m').erase n', m k * h m' n' k) /
      ‖pairPos r m' n'‖ ^ 3) • pairPos r m' n' = 0 := by
    have h0 : lam • pairPos r m' n' =
        ((Dynamics.totalMass m -
            ∑ k ∈ (Finset.univ.erase m').erase n', m k * h m' n' k) /
          ‖pairPos r m' n'‖ ^ 3) • pairPos r m' n' := by
      have h1 := congr_arg Neg.neg hmotion_mn
      rw [neg_neg, neg_add, neg_neg, one_mul] at h1
      rw [h1, ← neg_smul, ← add_smul]
      congr 1
      ring
    rw [sub_smul, h0, sub_self]
  have hlam_eq_mn : lam * ‖pairPos r m' n'‖ ^ 3 =
      Dynamics.totalMass m - ∑ k ∈ (Finset.univ.erase m').erase n', m k * h m' n' k := by
    have hsc := sub_eq_zero.mp ((smul_eq_zero.mp hlam_mn).resolve_right hqmn_ne)
    have hmul := congr_arg (· * ‖pairPos r m' n'‖ ^ 3) hsc
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hqmn_norm)] at hmul
    exact hmul
  have hmotion_ij := newtonianGrad_sub_eq_pairMotion 1 hm0 hM r i j
  rw [one_smul, hgrad_diff i j,
    inv_pairMass_smul_pairConstraintForce_eq_collinearTripleFactor_smul 1 hm0 hM hcol hr_ne i j]
    at hmotion_ij
  have hqij : pairPos r i j = a • pairPos r m' n' := pairPos_eq_collinearRatio_smul hcol hr_ne i j
  have hnorm_ij : ‖pairPos r i j‖ = |a| * ‖pairPos r m' n'‖ := by
    rw [hqij, norm_smul, Real.norm_eq_abs]
  have hlam_ij : (a * lam - (Dynamics.totalMass m * a / |a| ^ 3 -
      ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s) /
      ‖pairPos r m' n'‖ ^ 3) • pairPos r m' n' = 0 := by
    have h0 : (a * lam) • pairPos r m' n' =
        ((Dynamics.totalMass m * a / |a| ^ 3 -
            ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s) /
          ‖pairPos r m' n'‖ ^ 3) • pairPos r m' n' := by
      have h1 := congr_arg Neg.neg hmotion_ij
      rw [neg_neg, neg_add, neg_neg, one_mul, hnorm_ij, hqij, smul_smul, smul_smul] at h1
      rw [mul_comm a lam, h1, ← neg_smul, ← add_smul]
      congr 1
      have habs : |a| ≠ 0 := abs_ne_zero.mpr ha0
      field_simp [habs, hqmn_norm]
      ring
    rw [sub_smul, h0, sub_self]
  have hlam_eq_ij : a * (lam * ‖pairPos r m' n'‖ ^ 3) =
      Dynamics.totalMass m * a / |a| ^ 3 -
        ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s := by
    have hsc := sub_eq_zero.mp ((smul_eq_zero.mp hlam_ij).resolve_right hqmn_ne)
    have hmul := congr_arg (· * ‖pairPos r m' n'‖ ^ 3) hsc
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hqmn_norm)] at hmul
    linarith
  rw [← hlam_eq_ij, hlam_eq_mn]

/-- Equation (`\ref{collinE}`, line 395): specializing Eq. (`\ref{collinear}`) to $m' = 0, n' = 1$
and $i < j$ in a sequentially collinear central configuration. -/
theorem collinearRatio_zero_one_eq_of_isCentralConfig (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {i j : Fin N} (hij : i < j) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let a := collinearRatio r i₀ i₁ i j
    let h := collinearTripleFactor r i₀ i₁
    a * (Dynamics.totalMass m -
          ∑ k ∈ (Finset.univ.erase i₀).erase i₁, m k * h i₀ i₁ k) -
        Dynamics.totalMass m / a ^ 2 +
        ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s = 0 := by
  intro i₀ i₁ a h
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have ha_pos : 0 < a := collinearRatio_zero_one_pos hN hseq hij
  have heq := collinearRatio_eq_of_isCentralConfig hm hseq.collinear hcc h01 hij.ne
  change Dynamics.totalMass m * a / |a| ^ 3 -
      ∑ s ∈ (Finset.univ.erase i).erase j, m s * h i j s =
    a * (Dynamics.totalMass m - ∑ k ∈ (Finset.univ.erase i₀).erase i₁, m k * h i₀ i₁ k) at heq
  rw [abs_of_pos ha_pos] at heq
  have hdiv : Dynamics.totalMass m * a / a ^ 3 = Dynamics.totalMass m / a ^ 2 := by
    field_simp [ha_pos.ne']
  rw [hdiv] at heq
  linarith

end CollinearForceFactor

/-! ### Line-length collapse and lower bounds (Section 5.1) -/

section LineLengthBounds

variable {N : ℕ}

/-- Total length $L = \|\bm{q}_{0, N-1}\|$ of a collinear configuration of $N \ge 1$ bodies. -/
noncomputable def lineLength (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hN : 1 ≤ N) : ℝ :=
  ‖pairPos r ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖

lemma lineLength_def (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hN : 1 ≤ N) :
    lineLength r hN = ‖pairPos r ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ := by rfl

@[simp, grind =]
lemma lineLength_apply (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hN : 1 ≤ N) :
    lineLength r hN = ‖r ⟨0, hN⟩ - r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ := by
  simp only [lineLength_def, pairPos_apply]

/-- Effective collapsed mass $m_3^* = \sum_{k=2}^{N-1} m_k$ (`\label{m3star}`, 0-based). -/
def m3star (m : Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ (k : ℕ)), m k

lemma m3star_def (m : Fin N → ℝ) :
    m3star m = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ (k : ℕ)), m k := by rfl

@[simp, grind =]
lemma m3star_apply (m : Fin N → ℝ) :
    m3star m = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ (k : ℕ)), m k := by rfl

theorem m3star_eq_sum_erase (hN : 2 ≤ N) (m : Fin N → ℝ) :
    m3star m = ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, m k := by
  rw [m3star_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
  constructor
  · intro hk
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · have hv := congrArg Fin.val h
      dsimp only at hv
      omega
  · rintro ⟨h1, h0⟩
    by_contra hlt
    push Not at hlt
    rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with h | h
    · exact h0 (Fin.ext h)
    · exact h1 (Fin.ext h)

/-- Equation (`\ref{m3star}`): $m_3^* = M - m_0 - m_1$ for $N \ge 2$. -/
theorem m3star_eq_totalMass_sub (hN : 2 ≤ N) (m : Fin N → ℝ) :
    m3star m = Dynamics.totalMass m - m ⟨0, by omega⟩ - m ⟨1, by omega⟩ := by
  rw [m3star_eq_sum_erase hN, Dynamics.totalMass_def]
  have h01 : (⟨1, by omega⟩ : Fin N) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.add_sum_erase _ _ h01]
  ring

theorem m3star_pos (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) : 0 < m3star m := by
  rw [m3star_eq_sum_erase (by omega)]
  have hmem : (⟨2, hN⟩ : Fin N) ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact Finset.sum_pos' (fun k _ ↦ (hm k).le) ⟨⟨2, hN⟩, hmem, hm ⟨2, hN⟩⟩

private lemma m3star_eq_add_sum_erase_last (hN : 3 ≤ N) (m : Fin N → ℝ) :
    m3star m = m ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ +
      ∑ k ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase
          ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩, m k := by
  rw [m3star_eq_sum_erase (by omega)]
  have hmem : (⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin N) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true]
    omega
  exact (Finset.add_sum_erase _ m hmem).symm

/-- Equation (`\ref{length}`): for any sequentially collinear configuration with $N \ge 2$,
$L = (1 + \beta)\|\bm{q}_{01}\|$ where $\beta = a^{0,1}_{1,N-1}$. -/
theorem lineLength_eq_one_add_mul (hN : 2 ≤ N) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    lineLength r (by omega) = (1 + collinearRatio r i₀ i₁ i₁ iN) * ‖pairPos r i₀ i₁‖ := by
  intro i₀ i₁ iN
  have h0N : i₀ ≤ iN := Nat.zero_le _
  have hq_norm := collinearRatio_zero_one_eq_norm_div hN hr h0N
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have htri := collinearRatio_triangle r i₀ i₁ i₀ i₁ iN
  have hswap : collinearRatio r i₀ i₁ iN i₀ = -collinearRatio r i₀ i₁ i₀ iN :=
    collinearRatio_swap_right r i₀ i₁ iN i₀
  have hself : collinearRatio r i₀ i₁ i₀ i₁ = 1 :=
    collinearRatio_self (hr.isCollisionFree.ne h01)
  have ha0N : collinearRatio r i₀ i₁ i₀ iN = 1 + collinearRatio r i₀ i₁ i₁ iN := by linarith
  have hq01_ne : ‖pairPos r i₀ i₁‖ ≠ 0 :=
    norm_pairPos_ne_zero_of_isCollisionFree hr.isCollisionFree h01
  rw [lineLength_def]
  change ‖pairPos r i₀ iN‖ = _
  rw [← ha0N, hq_norm, div_mul_cancel₀ _ hq01_ne]

/-- Endpoint collapse function $E_N$ (`\label{ENdef}`, line 427):
$E_N(x) = M(x - x^{-2}) + (m_0 - x m_{N-1})(1 + x^{-2} - (1 + x)^{-2})$. -/
noncomputable def collinearEndFn (hN : 1 ≤ N) (m : Fin N → ℝ) (x : ℝ) : ℝ :=
  Dynamics.totalMass m * (x - 1 / x ^ 2) +
    (m ⟨0, hN⟩ - x * m ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
      (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2)

lemma collinearEndFn_def (hN : 1 ≤ N) (m : Fin N → ℝ) (x : ℝ) :
    collinearEndFn hN m x =
      Dynamics.totalMass m * (x - 1 / x ^ 2) +
        (m ⟨0, hN⟩ - x * m ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2) := by rfl

@[simp, grind =]
lemma collinearEndFn_apply (hN : 1 ≤ N) (m : Fin N → ℝ) (x : ℝ) :
    collinearEndFn hN m x =
      Dynamics.totalMass m * (x - (x ^ 2)⁻¹) +
        (m ⟨0, hN⟩ - x * m ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (1 + (x ^ 2)⁻¹ - ((1 + x) ^ 2)⁻¹) := by
  simp only [collinearEndFn_def, one_div]

private lemma collinearTripleFactor_zero_one_eq (hN : 2 ≤ N)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r) {k : Fin N}
    (hk : (⟨1, by omega⟩ : Fin N) < k) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let a := collinearRatio r i₀ i₁ i₁ k
    collinearTripleFactor r i₀ i₁ i₀ i₁ k = 1 + 1 / a ^ 2 - 1 / (1 + a) ^ 2 := by
  intro i₀ i₁ a
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have ha_pos : 0 < a := collinearRatio_zero_one_pos hN hseq hk
  have htri := collinearRatio_triangle r i₀ i₁ i₀ i₁ k
  have ha_k0 : collinearRatio r i₀ i₁ k i₀ = -(1 + a) := by
    have h1 := collinearRatio_self (hseq.isCollisionFree.ne h01)
    linarith
  rw [collinearTripleFactor_def]
  change collinearRatio r i₀ i₁ i₀ i₁ / |collinearRatio r i₀ i₁ i₀ i₁| ^ 3 +
      a / |a| ^ 3 + collinearRatio r i₀ i₁ k i₀ / |collinearRatio r i₀ i₁ k i₀| ^ 3 = _
  rw [collinearRatio_self (hseq.isCollisionFree.ne h01), ha_k0, abs_one, one_pow, div_one,
    abs_of_pos ha_pos, abs_neg, abs_of_pos (by linarith : 0 < 1 + a)]
  have h1 : a / a ^ 3 = 1 / a ^ 2 := by field_simp [ha_pos.ne']
  have h2 : -(1 + a) / (1 + a) ^ 3 = -(1 / (1 + a) ^ 2) := by
    field_simp [(by linarith : 0 < 1 + a).ne']
  rw [h1, h2]
  ring

/-- Equation (`\ref{ENeq}`, line 432):
$E_N(\beta) + \sum_{2 \le k < N-1} m_k (h^{0,1}_{1,N-1,k} - \beta h^{0,1}_{0,1,k}) = 0$. -/
theorem collinearEndFn_eq_of_isCentralConfig (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    let β := collinearRatio r i₀ i₁ i₁ iN
    collinearEndFn (by omega) m β +
      ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
        m k * (collinearTripleFactor r i₀ i₁ i₁ iN k -
          β * collinearTripleFactor r i₀ i₁ i₀ i₁ k) = 0 := by
  intro i₀ i₁ iN β
  have h1N : i₁ < iN := by simp [i₁, iN, Fin.lt_def]; omega
  have heq := collinearRatio_zero_one_eq_of_isCentralConfig (by omega) hm hseq hcc h1N
  dsimp only at heq
  change β * (Dynamics.totalMass m -
        ∑ k ∈ (Finset.univ.erase i₀).erase i₁, m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k) -
      Dynamics.totalMass m / β ^ 2 +
      ∑ s ∈ (Finset.univ.erase i₁).erase iN, m s * collinearTripleFactor r i₀ i₁ i₁ iN s = 0
    at heq
  have hiN_mem : iN ∈ (Finset.univ.erase i₀).erase i₁ := by
    simp [i₀, i₁, iN, Fin.ext_iff]; omega
  have hi0_mem : i₀ ∈ (Finset.univ.erase i₁).erase iN := by
    simp [i₀, i₁, iN, Fin.ext_iff]; omega
  have hsum1 : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k =
      m iN * collinearTripleFactor r i₀ i₁ i₀ i₁ iN +
        ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
          m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k :=
    (Finset.add_sum_erase _ _ hiN_mem).symm
  have hsum2 : ∑ s ∈ (Finset.univ.erase i₁).erase iN,
        m s * collinearTripleFactor r i₀ i₁ i₁ iN s =
      m i₀ * collinearTripleFactor r i₀ i₁ i₁ iN i₀ +
        ∑ s ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
          m s * collinearTripleFactor r i₀ i₁ i₁ iN s := by
    rw [← Finset.add_sum_erase _ _ hi0_mem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_erase]
    tauto
  have hcyc : collinearTripleFactor r i₀ i₁ i₁ iN i₀ = collinearTripleFactor r i₀ i₁ i₀ i₁ iN :=
    collinearTripleFactor_cyclic r i₀ i₁ i₀ i₁ iN
  have hval : collinearTripleFactor r i₀ i₁ i₀ i₁ iN = 1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2 :=
    collinearTripleFactor_zero_one_eq (by omega) hseq h1N
  rw [hsum1, hsum2, hcyc, hval] at heq
  have hcomb : ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
        m k * (collinearTripleFactor r i₀ i₁ i₁ iN k -
          β * collinearTripleFactor r i₀ i₁ i₀ i₁ k) =
      ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
        m k * collinearTripleFactor r i₀ i₁ i₁ iN k -
      β * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
        m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb, collinearEndFn_def]
  change Dynamics.totalMass m * (β - 1 / β ^ 2) +
      (m i₀ - β * m iN) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) +
      (∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
          m k * collinearTripleFactor r i₀ i₁ i₁ iN k -
        β * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
          m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k) = 0
  calc Dynamics.totalMass m * (β - 1 / β ^ 2) +
        (m i₀ - β * m iN) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) +
        (∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
            m k * collinearTripleFactor r i₀ i₁ i₁ iN k -
          β * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
            m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k)
      = β * (Dynamics.totalMass m -
            (m iN * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) +
              ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
                m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k)) -
          Dynamics.totalMass m / β ^ 2 +
          (m i₀ * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) +
            ∑ s ∈ ((Finset.univ.erase i₀).erase i₁).erase iN,
              m s * collinearTripleFactor r i₀ i₁ i₁ iN s) := by ring
    _ = 0 := heq

/-- Strict antitonicity of $x \mapsto 1 + x^{-2} - (1 + x)^{-2}$ on $(0, \infty)$. -/
theorem strictAntiOn_one_add_inv_sq_sub :
    StrictAntiOn (fun x : ℝ ↦ 1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hfx : 1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2 =
      1 + (1 / (x * (1 + x))) * (1 / x + 1 / (1 + x)) := by
    field_simp [hx0.ne', (by linarith : 1 + x ≠ 0)]
    ring
  have hfy : 1 + 1 / y ^ 2 - 1 / (1 + y) ^ 2 =
      1 + (1 / (y * (1 + y))) * (1 / y + 1 / (1 + y)) := by
    field_simp [hy0.ne', (by linarith : 1 + y ≠ 0)]
    ring
  dsimp only
  rw [hfx, hfy]
  have h1 : 1 / (y * (1 + y)) < 1 / (x * (1 + x)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have h2 : 1 / y + 1 / (1 + y) < 1 / x + 1 / (1 + x) :=
    add_lt_add (one_div_lt_one_div_of_lt hx0 hxy)
      (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have hmul : (1 / (y * (1 + y))) * (1 / y + 1 / (1 + y)) <
      (1 / (x * (1 + x))) * (1 / x + 1 / (1 + x)) :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  linarith

/-- Inequality (`\ref{boundh}`, line 443): for $1 < k < N - 1$ (0-based),
$h^{0,1}_{0,1,k} > 1 + \beta^{-2} - (1 + \beta)^{-2}$. -/
theorem collinearTripleFactor_zero_one_gt_of_lt (hN : 3 ≤ N)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r) {k : Fin N}
    (hk1 : (⟨1, by omega⟩ : Fin N) < k)
    (hkN : k < ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let β := collinearRatio r i₀ i₁ i₁ ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2 < collinearTripleFactor r i₀ i₁ i₀ i₁ k := by
  intro i₀ i₁ β
  have hak_pos : 0 < collinearRatio r i₀ i₁ i₁ k :=
    collinearRatio_zero_one_pos (by omega) hseq hk1
  have hlt : collinearRatio r i₀ i₁ i₁ k < β :=
    collinearRatio_zero_one_lt_of_lt (by omega) hseq hkN
  rw [collinearTripleFactor_zero_one_eq (by omega) hseq hk1]
  exact strictAntiOn_one_add_inv_sq_sub hak_pos (hak_pos.trans hlt) hlt

/-- For $1 < k < N - 1$ (0-based), $h^{0,1}_{1, N-1, k} \le 0$ (`line 456`). -/
theorem collinearTripleFactor_one_last_nonpos (hN : 3 ≤ N)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r) {k : Fin N}
    (hk1 : (⟨1, by omega⟩ : Fin N) < k)
    (hkN : k < ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    collinearTripleFactor r i₀ i₁ i₁ iN k ≤ 0 := by
  intro i₀ i₁ iN
  have ha1k_pos : 0 < collinearRatio r i₀ i₁ i₁ k :=
    collinearRatio_zero_one_pos (by omega) hseq hk1
  have hakN_pos : 0 < collinearRatio r i₀ i₁ k iN :=
    collinearRatio_zero_one_pos (by omega) hseq hkN
  have htri := collinearRatio_triangle r i₀ i₁ i₁ k iN
  have h1N : collinearRatio r i₀ i₁ i₁ iN =
      collinearRatio r i₀ i₁ i₁ k + collinearRatio r i₀ i₁ k iN := by
    have hsw := collinearRatio_swap_right r i₀ i₁ iN i₁
    linarith
  have hk1_neg : collinearRatio r i₀ i₁ k i₁ = -collinearRatio r i₀ i₁ i₁ k :=
    collinearRatio_swap_right r i₀ i₁ k i₁
  have hNk_neg : collinearRatio r i₀ i₁ iN k = -collinearRatio r i₀ i₁ k iN :=
    collinearRatio_swap_right r i₀ i₁ iN k
  rw [collinearTripleFactor_def]
  change collinearRatio r i₀ i₁ i₁ iN / |collinearRatio r i₀ i₁ i₁ iN| ^ 3 +
      collinearRatio r i₀ i₁ iN k / |collinearRatio r i₀ i₁ iN k| ^ 3 +
      collinearRatio r i₀ i₁ k i₁ / |collinearRatio r i₀ i₁ k i₁| ^ 3 ≤ 0
  rw [h1N, hNk_neg, hk1_neg, abs_of_pos (by linarith : 0 < collinearRatio r i₀ i₁ i₁ k +
      collinearRatio r i₀ i₁ k iN), abs_neg, abs_of_pos hakN_pos, abs_neg, abs_of_pos ha1k_pos]
  set x := collinearRatio r i₀ i₁ i₁ k
  set y := collinearRatio r i₀ i₁ k iN
  have hterm1 : (x + y) / (x + y) ^ 3 = 1 / (x + y) ^ 2 := by
    field_simp [(by linarith : 0 < x + y).ne']
  have hterm2 : -y / y ^ 3 = -(1 / y ^ 2) := by field_simp [hakN_pos.ne']
  have hterm3 : -x / x ^ 3 = -(1 / x ^ 2) := by field_simp [ha1k_pos.ne']
  rw [hterm1, hterm2, hterm3]
  have hlt : 1 / (x + y) ^ 2 < 1 / x ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos ha1k_pos 2) (by nlinarith)
  have hpos_y : 0 < 1 / y ^ 2 := one_div_pos.mpr (pow_pos hakN_pos 2)
  linarith

/-- Inequality (`\ref{eNineq}`, line 464): $E_N^*(\beta) \ge 0$, where
$E_N^*(\beta) = \mathrm{eulerCollinearFn}\ m_0\ m_1\ m_3^*\ \beta$. -/
theorem eulerCollinearFn_m3star_nonneg_at_beta (hN : 3 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    0 ≤ eulerCollinearFn (m i₀) (m i₁) (m3star m) (collinearRatio r i₀ i₁ i₁ iN) := by
  intro i₀ i₁ iN
  set β := collinearRatio r i₀ i₁ i₁ iN
  set S := ((Finset.univ.erase i₀).erase i₁).erase iN
  have h1N : i₁ < iN := by simp [i₁, iN, Fin.lt_def]; omega
  have hβ_pos : 0 < β := collinearRatio_zero_one_pos (by omega) hseq h1N
  have hEN_eq := collinearEndFn_eq_of_isCentralConfig hN hm hseq hcc
  dsimp only at hEN_eq
  have hsum_le : ∑ k ∈ S, m k * (collinearTripleFactor r i₀ i₁ i₁ iN k -
        β * collinearTripleFactor r i₀ i₁ i₀ i₁ k) ≤
      ∑ k ∈ S, -(β * m k * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ne_0 : k ≠ i₀ := by
      intro h; subst h; simp [S] at hk
    have hk_ne_1 : k ≠ i₁ := by
      intro h; subst h; simp [S] at hk
    have hk_ne_N : k ≠ iN := by
      intro h; subst h; simp [S] at hk
    have hk1 : i₁ < k := by
      rw [Fin.lt_def]
      have h0 : k.1 ≠ 0 := by simpa [i₀, Fin.ext_iff] using hk_ne_0
      have h1 : k.1 ≠ 1 := by simpa [i₁, Fin.ext_iff] using hk_ne_1
      change 1 < k.1; omega
    have hkN : k < iN := by
      rw [Fin.lt_def]
      have hN' : k.1 ≠ N - 1 := by simpa [iN, Fin.ext_iff] using hk_ne_N
      have hklt : k.1 < N := k.isLt
      change k.1 < N - 1; omega
    have hbnd := collinearTripleFactor_zero_one_gt_of_lt hN hseq hk1 hkN
    have hnonpos := collinearTripleFactor_one_last_nonpos hN hseq hk1 hkN
    dsimp only at hbnd hnonpos
    have hterm_le : collinearTripleFactor r i₀ i₁ i₁ iN k -
        β * collinearTripleFactor r i₀ i₁ i₀ i₁ k ≤
        -(β * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) := by
      have hβmul : β * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) <
          β * collinearTripleFactor r i₀ i₁ i₀ i₁ k :=
        mul_lt_mul_of_pos_left hbnd hβ_pos
      linarith
    calc m k * (collinearTripleFactor r i₀ i₁ i₁ iN k -
          β * collinearTripleFactor r i₀ i₁ i₀ i₁ k)
        ≤ m k * -(β * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) :=
          mul_le_mul_of_nonneg_left hterm_le (hm k).le
      _ = -(β * m k * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) := by ring
  have hsum_simp : ∑ k ∈ S, -(β * m k * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) =
      -(β * (∑ k ∈ S, m k) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hm3_sub : Dynamics.totalMass m = m i₀ + m i₁ + m3star m := by
    rw [m3star_eq_totalMass_sub (by omega)]
    dsimp only [i₀, i₁]
    ring
  have hm3_last : m3star m = m iN + ∑ k ∈ S, m k := m3star_eq_add_sum_erase_last hN m
  have hE_rel : eulerCollinearFn (m i₀) (m i₁) (m3star m) β =
      collinearEndFn (by omega) m β -
        β * (∑ k ∈ S, m k) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) := by
    rw [eulerCollinearFn_def, collinearEndFn_def, hm3_sub, hm3_last]
    change (m i₀ + m i₁ + (m iN + ∑ k ∈ S, m k)) * (β - 1 / β ^ 2) +
        (m i₀ - (m iN + ∑ k ∈ S, m k) * β) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) =
      (m i₀ + m i₁ + (m iN + ∑ k ∈ S, m k)) * (β - 1 / β ^ 2) +
        (m i₀ - β * m iN) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2) -
        β * (∑ k ∈ S, m k) * (1 + 1 / β ^ 2 - 1 / (1 + β) ^ 2)
    ring
  rw [hE_rel]
  linarith

/-- Inequality (`\ref{betaineq}`, line 483): $\beta \ge \beta^*$ where $\beta^*$ is the unique
positive root of $E_N^*(x) = \mathrm{eulerCollinearFn}\ m_0\ m_1\ m_3^*\ x$. -/
theorem betaStar_le_collinearRatio (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {βStar : ℝ} (hβStar_pos : 0 < βStar)
    (hβStar_eq : eulerCollinearFn (m ⟨0, by omega⟩) (m ⟨1, by omega⟩) (m3star m) βStar = 0) :
    βStar ≤ collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  have h1N : (⟨1, by omega⟩ : Fin N) < ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    simp [Fin.lt_def]; omega
  have hβ_pos : 0 < collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
    collinearRatio_zero_one_pos (by omega) hseq h1N
  have hnonneg := eulerCollinearFn_m3star_nonneg_at_beta hN hm hseq hcc
  have hm3 : 0 < m3star m := m3star_pos hN hm
  have hmono := strictMonoOn_eulerCollinearFn (hm ⟨0, by omega⟩).le (hm ⟨1, by omega⟩).le hm3.le
    (by linarith [hm ⟨0, by omega⟩, hm ⟨1, by omega⟩])
  exact (hmono.le_iff_le hβStar_pos hβ_pos).mp (hβStar_eq.le.trans hnonneg)

/-- Line-length ratio bound (`line 488`): $L / \|\bm{q}_{01}\| \ge 1 + \beta^*$. -/
theorem one_add_betaStar_le_lineLength_div (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {βStar : ℝ} (hβStar_pos : 0 < βStar)
    (hβStar_eq : eulerCollinearFn (m ⟨0, by omega⟩) (m ⟨1, by omega⟩) (m3star m) βStar = 0) :
    1 + βStar ≤ lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ := by
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hq01_ne : ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ ≠ 0 :=
    norm_pairPos_ne_zero_of_isCollisionFree hseq.isCollisionFree h01
  have hlen := lineLength_eq_one_add_mul (by omega) hseq
  dsimp only at hlen
  have hdiv : lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ =
      1 + collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
        ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    rw [hlen, mul_div_cancel_right₀ _ hq01_ne]
  rw [hdiv]
  linarith [betaStar_le_collinearRatio hN hm hseq hcc hβStar_pos hβStar_eq]

private lemma lineLength_div_ge_of_m3star_bound (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {L : ℝ}
    (hL : ∀ xStar : ℝ, 0 < xStar →
      eulerCollinearFn (m ⟨0, by omega⟩) (m ⟨1, by omega⟩) (m3star m) xStar = 0 →
      m3star m = Dynamics.totalMass m - m ⟨0, by omega⟩ - m ⟨1, by omega⟩ → L ≤ xStar) :
    lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ ≥ 1 + L := by
  have hm0 := hm ⟨0, by omega⟩
  have hm1 := hm ⟨1, by omega⟩
  have hm3 := m3star_pos hN hm
  obtain ⟨βStar, ⟨hβStar_pos, hβStar_eq⟩, _⟩ :=
    existsUnique_pos_eulerCollinearFn_eq_zero hm0 hm1.le hm3
  have hm3_sub := m3star_eq_totalMass_sub (by omega) m
  have hL_le : L ≤ βStar := hL βStar hβStar_pos hβStar_eq hm3_sub
  have hlen := one_add_betaStar_le_lineLength_div hN hm hseq hcc hβStar_pos hβStar_eq
  linarith

/-- **N-body collinear length bound 1 (line 494)**:
if $2 m_0 + m_1 \ge M$, then $L / q_{01} \ge 1 + \sqrt{m_3^* / m_0}$. -/
theorem nBodyCollinear_length_bound_one (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hregime : 2 * m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≥ Dynamics.totalMass m) :
    lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ ≥
      1 + Real.sqrt (m3star m / m ⟨0, by omega⟩) := by
  refine lineLength_div_ge_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦ ?_
  have hm0 := hm ⟨0, by omega⟩
  have hm1 := hm ⟨1, by omega⟩
  have hm3 := m3star_pos hN hm
  have hm3_le_m0 : m3star m ≤ m ⟨0, by omega⟩ := by linarith
  by_cases hdom : m ⟨0, by omega⟩ > (4 / 3 : ℝ) * (m3star m + m ⟨1, by omega⟩)
  · exact (threeBodyCollinear_bound_one hm0 hm1.le hm3 hpos heq hdom).1
  · push Not at hdom
    exact (threeBodyCollinear_bound_two hm0 hm1.le hm3 hpos heq hdom hm3_le_m0).1

/-- **N-body collinear length bound 2 (line 496)**:
if $\frac{7}{3}(m_0 + m_1) \ge M \ge 2 m_0 + m_1$, then $L / q_{01} \ge 2$. -/
theorem nBodyCollinear_length_bound_two (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hupper : (7 / 3 : ℝ) * (m ⟨0, by omega⟩ + m ⟨1, by omega⟩) ≥ Dynamics.totalMass m)
    (hlower : Dynamics.totalMass m ≥ 2 * m ⟨0, by omega⟩ + m ⟨1, by omega⟩) :
    lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ ≥ 2 := by
  have h := lineLength_div_ge_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦
    (threeBodyCollinear_bound_three (hm ⟨0, by omega⟩) (hm ⟨1, by omega⟩).le
      (m3star_pos hN hm) hpos heq (by linarith) (by linarith)).1
  linarith

/-- **N-body collinear length bound 3 (lines 498–501)**:
if $M > \frac{7}{3}(m_0 + m_1)$, then $L / q_{01} \ge 1 + \sigma^*$ where $\sigma^*$ is the
unique positive root of `sigmaQuartic ((m 0 + m 1) / m3star m)`. -/
theorem nBodyCollinear_length_bound_three (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hdom : Dynamics.totalMass m > (7 / 3 : ℝ) * (m ⟨0, by omega⟩ + m ⟨1, by omega⟩)) :
    lineLength r (by omega) / ‖pairPos r ⟨0, by omega⟩ ⟨1, by omega⟩‖ ≥
      1 + sigmaRoot ((m ⟨0, by omega⟩ + m ⟨1, by omega⟩) / m3star m) :=
  lineLength_div_ge_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦
    (threeBodyCollinear_bound_four (hm ⟨0, by omega⟩) (hm ⟨1, by omega⟩).le
      (m3star_pos hN hm) hpos heq (by linarith)).1

end LineLengthBounds

/-! ### Contraction onto body 3 and upper bounds (Section 5.2) -/

section InnerContractionBounds

variable {N : ℕ}

private lemma m3star_eq_add_sum_erase_two (hN : 3 ≤ N) (m : Fin N → ℝ) :
    m3star m = m ⟨2, hN⟩ +
      ∑ k ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨2, hN⟩, m k := by
  rw [m3star_eq_sum_erase (by omega)]
  have hmem : (⟨2, hN⟩ : Fin N) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true]
    omega
  exact (Finset.add_sum_erase _ m hmem).symm

/-- Inner collapse function $E_3$ (`\label{E3def}`, line 534):
$E_3(x) = M(x - x^{-2}) + (m_0 - x m_2)(1 + x^{-2} - (1 + x)^{-2})$. -/
noncomputable def collinearInnerFn (hN : 3 ≤ N) (m : Fin N → ℝ) (x : ℝ) : ℝ :=
  Dynamics.totalMass m * (x - 1 / x ^ 2) +
    (m ⟨0, by omega⟩ - x * m ⟨2, hN⟩) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2)

lemma collinearInnerFn_def (hN : 3 ≤ N) (m : Fin N → ℝ) (x : ℝ) :
    collinearInnerFn hN m x =
      Dynamics.totalMass m * (x - 1 / x ^ 2) +
        (m ⟨0, by omega⟩ - x * m ⟨2, hN⟩) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2) := by rfl

@[simp, grind =]
lemma collinearInnerFn_apply (hN : 3 ≤ N) (m : Fin N → ℝ) (x : ℝ) :
    collinearInnerFn hN m x =
      Dynamics.totalMass m * (x - (x ^ 2)⁻¹) +
        (m ⟨0, by omega⟩ - x * m ⟨2, hN⟩) * (1 + (x ^ 2)⁻¹ - ((1 + x) ^ 2)⁻¹) := by
  simp only [collinearInnerFn_def, one_div]

/-- Equation (`\ref{E3eq}`, line 539):
$E_3(\alpha) + \sum_{k \ge 3} m_k (h^{0,1}_{1,2,k} - \alpha h^{0,1}_{0,1,k}) = 0$. -/
theorem collinearInnerFn_eq_of_isCentralConfig (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let i₂ : Fin N := ⟨2, hN⟩
    let α := collinearRatio r i₀ i₁ i₁ i₂
    collinearInnerFn hN m α +
      ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
        m k * (collinearTripleFactor r i₀ i₁ i₁ i₂ k -
          α * collinearTripleFactor r i₀ i₁ i₀ i₁ k) = 0 := by
  intro i₀ i₁ i₂ α
  have h12 : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
  have heq := collinearRatio_zero_one_eq_of_isCentralConfig (by omega) hm hseq hcc h12
  dsimp only at heq
  change α * (Dynamics.totalMass m -
        ∑ k ∈ (Finset.univ.erase i₀).erase i₁, m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k) -
      Dynamics.totalMass m / α ^ 2 +
      ∑ s ∈ (Finset.univ.erase i₁).erase i₂, m s * collinearTripleFactor r i₀ i₁ i₁ i₂ s = 0
    at heq
  have hi2_mem : i₂ ∈ (Finset.univ.erase i₀).erase i₁ := by
    simp [i₀, i₁, i₂, Fin.ext_iff]
  have hi0_mem : i₀ ∈ (Finset.univ.erase i₁).erase i₂ := by
    simp [i₀, i₁, i₂, Fin.ext_iff]
  have hsum1 : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k =
      m i₂ * collinearTripleFactor r i₀ i₁ i₀ i₁ i₂ +
        ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
          m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k :=
    (Finset.add_sum_erase _ _ hi2_mem).symm
  have hsum2 : ∑ s ∈ (Finset.univ.erase i₁).erase i₂,
        m s * collinearTripleFactor r i₀ i₁ i₁ i₂ s =
      m i₀ * collinearTripleFactor r i₀ i₁ i₁ i₂ i₀ +
        ∑ s ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
          m s * collinearTripleFactor r i₀ i₁ i₁ i₂ s := by
    rw [← Finset.add_sum_erase _ _ hi0_mem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_erase]
    tauto
  have hcyc : collinearTripleFactor r i₀ i₁ i₁ i₂ i₀ = collinearTripleFactor r i₀ i₁ i₀ i₁ i₂ :=
    collinearTripleFactor_cyclic r i₀ i₁ i₀ i₁ i₂
  have hval : collinearTripleFactor r i₀ i₁ i₀ i₁ i₂ = 1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2 :=
    collinearTripleFactor_zero_one_eq (by omega) hseq h12
  rw [hsum1, hsum2, hcyc, hval] at heq
  have hcomb : ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
        m k * (collinearTripleFactor r i₀ i₁ i₁ i₂ k -
          α * collinearTripleFactor r i₀ i₁ i₀ i₁ k) =
      ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
        m k * collinearTripleFactor r i₀ i₁ i₁ i₂ k -
      α * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
        m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb, collinearInnerFn_def]
  change Dynamics.totalMass m * (α - 1 / α ^ 2) +
      (m i₀ - α * m i₂) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) +
      (∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
          m k * collinearTripleFactor r i₀ i₁ i₁ i₂ k -
        α * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
          m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k) = 0
  calc Dynamics.totalMass m * (α - 1 / α ^ 2) +
        (m i₀ - α * m i₂) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) +
        (∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
            m k * collinearTripleFactor r i₀ i₁ i₁ i₂ k -
          α * ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
            m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k)
      = α * (Dynamics.totalMass m -
            (m i₂ * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) +
              ∑ k ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
                m k * collinearTripleFactor r i₀ i₁ i₀ i₁ k)) -
          Dynamics.totalMass m / α ^ 2 +
          (m i₀ * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) +
            ∑ s ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
              m s * collinearTripleFactor r i₀ i₁ i₁ i₂ s) := by ring
    _ = 0 := heq

/-- Inequality (`\label{boundh2}`, line 545): for $k \ge 2$ (0-based),
$h^{0,1}_{0,1,k} \le 1 + \alpha^{-2} - (1 + \alpha)^{-2}$. -/
theorem collinearTripleFactor_zero_one_le_of_ge (hN : 3 ≤ N)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r) {k : Fin N}
    (hk2 : ⟨2, hN⟩ ≤ k) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let α := collinearRatio r i₀ i₁ i₁ ⟨2, hN⟩
    collinearTripleFactor r i₀ i₁ i₀ i₁ k ≤ 1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2 := by
  intro i₀ i₁ α
  have h12 : i₁ < ⟨2, hN⟩ := by simp [i₁, Fin.lt_def]
  have h1k : i₁ < k := lt_of_lt_of_le h12 hk2
  have hα_pos : 0 < α := collinearRatio_zero_one_pos (by omega) hseq h12
  have hak_pos : 0 < collinearRatio r i₀ i₁ i₁ k :=
    collinearRatio_zero_one_pos (by omega) hseq h1k
  rw [collinearTripleFactor_zero_one_eq (by omega) hseq h1k]
  rcases eq_or_lt_of_le hk2 with rfl | h2k
  · exact le_rfl
  · exact (strictAntiOn_one_add_inv_sq_sub hα_pos hak_pos
      (collinearRatio_zero_one_lt_of_lt (by omega) hseq h2k)).le

/-- For $k \ge 3$ (0-based, i.e., $k > 2$), $h^{0,1}_{1,2,k} > 0$ (`line 558`). -/
theorem collinearTripleFactor_one_two_pos (hN : 3 ≤ N)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r) {k : Fin N}
    (hk2 : ⟨2, hN⟩ < k) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let i₂ : Fin N := ⟨2, hN⟩
    0 < collinearTripleFactor r i₀ i₁ i₁ i₂ k := by
  intro i₀ i₁ i₂
  have h12 : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
  have hα_pos : 0 < collinearRatio r i₀ i₁ i₁ i₂ :=
    collinearRatio_zero_one_pos (by omega) hseq h12
  have h2k_pos : 0 < collinearRatio r i₀ i₁ i₂ k :=
    collinearRatio_zero_one_pos (by omega) hseq hk2
  have htri := collinearRatio_triangle r i₀ i₁ i₁ i₂ k
  have hk1 : collinearRatio r i₀ i₁ k i₁ =
      -(collinearRatio r i₀ i₁ i₁ i₂ + collinearRatio r i₀ i₁ i₂ k) := by linarith
  rw [collinearTripleFactor_def]
  change 0 < collinearRatio r i₀ i₁ i₁ i₂ / |collinearRatio r i₀ i₁ i₁ i₂| ^ 3 +
      collinearRatio r i₀ i₁ i₂ k / |collinearRatio r i₀ i₁ i₂ k| ^ 3 +
      collinearRatio r i₀ i₁ k i₁ / |collinearRatio r i₀ i₁ k i₁| ^ 3
  rw [hk1, abs_of_pos hα_pos, abs_of_pos h2k_pos, abs_neg,
    abs_of_pos (by linarith : 0 < collinearRatio r i₀ i₁ i₁ i₂ + collinearRatio r i₀ i₁ i₂ k)]
  set x := collinearRatio r i₀ i₁ i₁ i₂
  set y := collinearRatio r i₀ i₁ i₂ k
  have hx1 : x / x ^ 3 = 1 / x ^ 2 := by field_simp [hα_pos.ne']
  have hy1 : y / y ^ 3 = 1 / y ^ 2 := by field_simp [h2k_pos.ne']
  have hxy1 : -(x + y) / (x + y) ^ 3 = -(1 / (x + y) ^ 2) := by
    field_simp [(by linarith : 0 < x + y).ne']
  rw [hx1, hy1, hxy1]
  have hlt : 1 / (x + y) ^ 2 < 1 / x ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos hα_pos 2) (by nlinarith)
  have hpos_y : 0 < 1 / y ^ 2 := one_div_pos.mpr (pow_pos h2k_pos 2)
  linarith

/-- Inequality (`\ref{e3ineq}`, line 566): $E_3^*(\alpha) \le 0$, where
$E_3^*(\alpha) = \mathrm{eulerCollinearFn}\ m_0\ m_1\ m_3^*\ \alpha$. -/
theorem eulerCollinearFn_m3star_nonpos_at_alpha (hN : 3 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let i₂ : Fin N := ⟨2, hN⟩
    eulerCollinearFn (m i₀) (m i₁) (m3star m) (collinearRatio r i₀ i₁ i₁ i₂) ≤ 0 := by
  intro i₀ i₁ i₂
  set α := collinearRatio r i₀ i₁ i₁ i₂
  set S' := ((Finset.univ.erase i₀).erase i₁).erase i₂
  have h12 : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
  have hα_pos : 0 < α := collinearRatio_zero_one_pos (by omega) hseq h12
  have hE3_eq := collinearInnerFn_eq_of_isCentralConfig hN hm hseq hcc
  dsimp only at hE3_eq
  have hsum_ge : ∑ k ∈ S', -(α * m k * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)) ≤
      ∑ k ∈ S', m k * (collinearTripleFactor r i₀ i₁ i₁ i₂ k -
        α * collinearTripleFactor r i₀ i₁ i₀ i₁ k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ne_0 : k ≠ i₀ := by
      intro h; subst h; simp [S'] at hk
    have hk_ne_1 : k ≠ i₁ := by
      intro h; subst h; simp [S'] at hk
    have hk_ne_2 : k ≠ i₂ := by
      intro h; subst h; simp [S'] at hk
    have hk2 : i₂ < k := by
      rw [Fin.lt_def]
      have h0 : k.1 ≠ 0 := by simpa [i₀, Fin.ext_iff] using hk_ne_0
      have h1 : k.1 ≠ 1 := by simpa [i₁, Fin.ext_iff] using hk_ne_1
      have h2 : k.1 ≠ 2 := by simpa [i₂, Fin.ext_iff] using hk_ne_2
      change 2 < k.1; omega
    have hbnd := collinearTripleFactor_zero_one_le_of_ge hN hseq hk2.le
    have hpos := collinearTripleFactor_one_two_pos hN hseq hk2
    dsimp only at hbnd hpos
    have hterm_ge : -(α * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)) ≤
        collinearTripleFactor r i₀ i₁ i₁ i₂ k -
          α * collinearTripleFactor r i₀ i₁ i₀ i₁ k := by
      have hαmul : α * collinearTripleFactor r i₀ i₁ i₀ i₁ k ≤
          α * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) :=
        mul_le_mul_of_nonneg_left hbnd hα_pos.le
      linarith
    calc -(α * m k * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2))
        = m k * -(α * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)) := by ring
      _ ≤ m k * (collinearTripleFactor r i₀ i₁ i₁ i₂ k -
            α * collinearTripleFactor r i₀ i₁ i₀ i₁ k) :=
          mul_le_mul_of_nonneg_left hterm_ge (hm k).le
  have hsum_simp : ∑ k ∈ S', -(α * m k * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)) =
      -(α * (∑ k ∈ S', m k) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hm3_sub : Dynamics.totalMass m = m i₀ + m i₁ + m3star m := by
    rw [m3star_eq_totalMass_sub (by omega)]
    dsimp only [i₀, i₁]
    ring
  have hm3_two : m3star m = m i₂ + ∑ k ∈ S', m k := m3star_eq_add_sum_erase_two hN m
  have hE_rel : eulerCollinearFn (m i₀) (m i₁) (m3star m) α =
      collinearInnerFn hN m α -
        α * (∑ k ∈ S', m k) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) := by
    rw [eulerCollinearFn_def, collinearInnerFn_def, hm3_sub, hm3_two]
    change (m i₀ + m i₁ + (m i₂ + ∑ k ∈ S', m k)) * (α - 1 / α ^ 2) +
        (m i₀ - (m i₂ + ∑ k ∈ S', m k) * α) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) =
      (m i₀ + m i₁ + (m i₂ + ∑ k ∈ S', m k)) * (α - 1 / α ^ 2) +
        (m i₀ - α * m i₂) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2) -
        α * (∑ k ∈ S', m k) * (1 + 1 / α ^ 2 - 1 / (1 + α) ^ 2)
    ring
  rw [hE_rel]
  linarith

/-- Inequality (`\ref{alphaineq}`, line 584): $\alpha \le \alpha^*$ where $\alpha^*$ is the
unique positive root of $E_3^*(x) = \mathrm{eulerCollinearFn}\ m_0\ m_1\ m_3^*\ x$. -/
theorem collinearRatio_le_alphaStar (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {αStar : ℝ} (hαStar_pos : 0 < αStar)
    (hαStar_eq : eulerCollinearFn (m ⟨0, by omega⟩) (m ⟨1, by omega⟩) (m3star m) αStar = 0) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ ≤ αStar := by
  have h12 : (⟨1, by omega⟩ : Fin N) < ⟨2, hN⟩ := by simp [Fin.lt_def]
  have hα_pos : 0 < collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ :=
    collinearRatio_zero_one_pos (by omega) hseq h12
  have hnonpos := eulerCollinearFn_m3star_nonpos_at_alpha hN hm hseq hcc
  have hm3 : 0 < m3star m := m3star_pos hN hm
  have hmono := strictMonoOn_eulerCollinearFn (hm ⟨0, by omega⟩).le (hm ⟨1, by omega⟩).le hm3.le
    (by linarith [hm ⟨0, by omega⟩, hm ⟨1, by omega⟩])
  exact (hmono.le_iff_le hα_pos hαStar_pos).mp (hnonpos.trans hαStar_eq.ge)

private lemma alpha_le_of_m3star_bound (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r) {U : ℝ}
    (hU : ∀ xStar : ℝ, 0 < xStar →
      eulerCollinearFn (m ⟨0, by omega⟩) (m ⟨1, by omega⟩) (m3star m) xStar = 0 →
      m3star m = Dynamics.totalMass m - m ⟨0, by omega⟩ - m ⟨1, by omega⟩ → xStar ≤ U) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ ≤ U := by
  have hm0 := hm ⟨0, by omega⟩
  have hm1 := hm ⟨1, by omega⟩
  have hm3 := m3star_pos hN hm
  obtain ⟨αStar, ⟨hαStar_pos, hαStar_eq⟩, _⟩ :=
    existsUnique_pos_eulerCollinearFn_eq_zero hm0 hm1.le hm3
  have hm3_sub := m3star_eq_totalMass_sub (by omega) m
  exact (collinearRatio_le_alphaStar hN hm hseq hcc hαStar_pos hαStar_eq).trans
    (hU αStar hαStar_pos hαStar_eq hm3_sub)

/-- **N-body collinear inner bound 1 (lines 590–594)**:
if $\frac{7}{4} m_0 > M$, then $\alpha \le \tau^*$ where $\tau^*$ is the unique positive root of
`tauQuartic ((m 1 + m3star m) / m 0)`. -/
theorem nBodyCollinear_alpha_bound_one (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hdom : (7 / 4 : ℝ) * m ⟨0, by omega⟩ > Dynamics.totalMass m) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ ≤
      tauRoot ((m ⟨1, by omega⟩ + m3star m) / m ⟨0, by omega⟩) :=
  alpha_le_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦
    (threeBodyCollinear_bound_one (hm ⟨0, by omega⟩) (hm ⟨1, by omega⟩).le
      (m3star_pos hN hm) hpos heq (by linarith)).2

/-- **N-body collinear inner bound 2 (line 596)**:
if $2 m_0 + m_1 \ge M \ge \frac{7}{4} m_0$, then $\alpha \le 1$. -/
theorem nBodyCollinear_alpha_bound_two (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hupper : 2 * m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≥ Dynamics.totalMass m)
    (hlower : Dynamics.totalMass m ≥ (7 / 4 : ℝ) * m ⟨0, by omega⟩) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ ≤ 1 :=
  alpha_le_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦
    (threeBodyCollinear_bound_two (hm ⟨0, by omega⟩) (hm ⟨1, by omega⟩).le
      (m3star_pos hN hm) hpos heq (by linarith) (by linarith)).2

/-- **N-body collinear inner bound 3 (line 598)**:
if $M \ge 2 m_0 + m_1$, then $\alpha \le \sqrt{m_3^* / m_0}$. -/
theorem nBodyCollinear_alpha_bound_three (hN : 3 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hseq : IsSequentialCollinear r)
    (hcc : Dynamics.IsCentralConfig m r)
    (hregime : Dynamics.totalMass m ≥ 2 * m ⟨0, by omega⟩ + m ⟨1, by omega⟩) :
    collinearRatio r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, hN⟩ ≤
      Real.sqrt (m3star m / m ⟨0, by omega⟩) := by
  refine alpha_le_of_m3star_bound hN hm hseq hcc fun _ hpos heq hm3_sub ↦ ?_
  have hm0 := hm ⟨0, by omega⟩
  have hm1 := hm ⟨1, by omega⟩
  have hm3 := m3star_pos hN hm
  have hm0_le_m3 : m ⟨0, by omega⟩ ≤ m3star m := by linarith
  by_cases hdom : m3star m > (4 / 3 : ℝ) * (m ⟨0, by omega⟩ + m ⟨1, by omega⟩)
  · exact (threeBodyCollinear_bound_four hm0 hm1.le hm3 hpos heq hdom).2
  · push Not at hdom
    exact (threeBodyCollinear_bound_three hm0 hm1.le hm3 hpos heq hdom hm0_le_m3).2

end InnerContractionBounds

/-! ### Non-vacuity check (N = 4 and general N ≥ 2) -/

section NonVacuity

private noncomputable def realToXAxis : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (![x, 0, 0] : Fin 3 → ℝ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For any $N \ge 2$ and positive mass tuple $m : \mathrm{Fin}\, N \to \mathbb{R}$, lifting
`Dynamics.exists_strictMono_isCentralConfiguration_real` onto the $x$-axis produces a sequentially
collinear Newtonian central configuration in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isSequentialCollinear_isCentralConfig {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) :
    ∃ r : Fin N → EuclideanSpace ℝ (Fin 3),
      IsSequentialCollinear r ∧ Dynamics.IsCentralConfig m r := by
  obtain ⟨s, hs_mono, hs_cc⟩ := Dynamics.exists_strictMono_isCentralConfiguration_real hN hm
  let r : Fin N → EuclideanSpace ℝ (Fin 3) := realToXAxis ∘ s
  let u : EuclideanSpace ℝ (Fin 3) := realToXAxis 1
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [realToXAxis.norm_map, norm_one]
  have hseq : IsSequentialCollinear r := by
    rw [isSequentialCollinear_iff]
    refine ⟨u, 0, s, hu, hs_mono, fun k ↦ ?_⟩
    rw [sub_zero]
    dsimp only [r, Function.comp_apply, u]
    rw [← map_smul, smul_eq_mul, mul_one]
  have hcc : Dynamics.IsCentralConfig m r :=
    (Dynamics.isCentralConfig_comp_linearIsometry_iff realToXAxis).mpr
      (hs_cc.isCentralConfig hm hN)
  exact ⟨r, hseq, hcc⟩

/-- Non-vacuity check for $N = 4$: the standing hypotheses `(3 ≤ N, ∀ k, 0 < m k,
IsSequentialCollinear r, Dynamics.IsCentralConfig m r)` are inhabited for unit masses on
`Fin 4`. -/
theorem nBodyCollinear_fin_four_nonvacuity :
    ∃ (N : ℕ) (m : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)),
      3 ≤ N ∧ (∀ k, 0 < m k) ∧ IsSequentialCollinear r ∧ Dynamics.IsCentralConfig m r := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  have hm : ∀ k : Fin 4, 0 < m k := fun _ ↦ zero_lt_one
  obtain ⟨r, hseq, hcc⟩ := exists_isSequentialCollinear_isCentralConfig (by decide : 2 ≤ 4) hm
  exact ⟨4, m, r, by decide, hm, hseq, hcc⟩

end NonVacuity

end Papers.arxiv_2410_14736
