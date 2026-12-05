module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beatrice Maier, Tim Netzer,
"A Note on the Carathéodory Number of the Joint Numerical Range", arXiv:2409.04444,
https://arxiv.org/abs/2409.04444.
Original paper copyright (c) 2024 Beatrice Maier and Tim Netzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.FenchelBunt
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2409_04444.PathConnectedSection

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.FongSourour

/-!
# Carathéodory Number Bounds for the Joint Numerical Range

This module formalizes Theorem 2.2 and the surrounding classical convexity bounds from
Beatrice Maier and Tim Netzer, *"A Note on the Carathéodory Number of the Joint Numerical Range"*
(`arXiv:2409.04444`):

- **Baseline Fenchel–Bunt bound (Section 1)**: for $d \ge 1$ and bounded operators
  $T_1, \dots, T_d \in \mathcal{B}(H)$, $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d$.
- **Main theorem Part 1 (Theorem 2.2)**: for $d \ge 2$ and self-adjoint operators
  $T_1, \dots, T_d \in \mathcal{B}(H)_{\mathrm{sa}}$ on a complex Hilbert space $H$,
  $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d - 1$.
- **Main theorem Part 2 (Theorem 2.2)**: when $d \ge 3$ and $\dim_{\mathbb{C}} H \ge 3$ (cardinal
  rank `3 ≤ Module.rank ℂ H`, including infinite-dimensional Hilbert spaces),
  $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d - 2$.
- **Classical convexity corollaries (Section 1)**: Toeplitz–Hausdorff convexity for $d \le 2$ and
  Au-Yeung–Poon convexity for $d = 3$ and $\dim_{\mathbb{C}} H \ge 3$.
- **Intended-domain non-vacuity and sharpness**:
  - Concrete non-degenerate family of rank-$1$ self-adjoint coordinate projections on the
    infinite-dimensional space `lp (fun _ : ℕ ↦ ℂ) 2`, jointly satisfying every hypothesis of
    the $\dim_{\mathbb{C}} H \ge 3$ bound and spanning all three standard basis vectors of
    $\mathbb{R}^3$.
  - Sharpness at $d = 3$ on `EuclideanSpace ℂ (Fin 2)`: the three $2 \times 2$ Pauli operators
    satisfy $\mathfrak{c}(\mathcal{W}(\sigma_z, \sigma_x, \sigma_y)) = 2 = d - 1$, showing both
    that the `d - 1` bound is attained and that the $\dim_{\mathbb{C}} H \ge 3$ hypothesis in
    `d - 2` cannot be dropped.

## Main declarations (in `Papers.arxiv_2409_04444`)

- `caratheodoryNumber_hermitianJointNumericalRange_le_dim`: baseline Fenchel–Bunt bound `≤ d`
  (`1 ≤ d`).
- `caratheodoryNumber_hermitianJointNumericalRange_le`: main bound `≤ d - 1` for `2 ≤ d`
  (Theorem 2.2, part 1).
- `caratheodoryNumber_hermitianJointNumericalRange_le_sub_two`: improved bound `≤ d - 2` for
  `3 ≤ d` and `3 ≤ Module.rank ℂ H` (Theorem 2.2, part 2).
- `convex_hermitianJointNumericalRange_of_le_two`,
  `convex_hermitianJointNumericalRange_fin_three`: Toeplitz–Hausdorff ($d \le 2$) and
  Au-Yeung–Poon ($d = 3$, $\dim_{\mathbb{C}} H \ge 3$) convexity corollaries.
- `lpTwoRankOneProj`, `lpTwoRankOneProj_def`, `isSelfAdjoint_lpTwoRankOneProj`,
  `infiniteDim_hermitianJointNumericalRange_witness`, `caratheodoryNumber_pauliFinTwoOperators`:
  infinite-dimensional joint non-vacuity and Pauli $d = 3$ sharpness witness.

## Source correspondence

- `Joint_Numerical_Range.tex` (in `Papers.arxiv_2409_04444`):
  - Section 1, Fenchel–Bunt bound: `caratheodoryNumber_hermitianJointNumericalRange_le_dim`.
  - Section 1, Toeplitz–Hausdorff (`d ≤ 2`) and Au-Yeung–Poon (`d = 3`, `dim H ≥ 3`) remarks:
    `convex_hermitianJointNumericalRange_of_le_two`,
    `convex_hermitianJointNumericalRange_fin_three`.
  - Section 2, Theorem 2.2: `caratheodoryNumber_hermitianJointNumericalRange_le`,
    `caratheodoryNumber_hermitianJointNumericalRange_le_sub_two`.
-/

@[expose] public section

noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2409_04444

section MainCaratheodoryBounds

private lemma card_convexHull_reduction_of_isPreconnected_section {d k : ℕ}
    (hk : 1 ≤ k) (hk_le : k ≤ d) {W : Set (Fin d → ℝ)}
    (hstep : ∀ p ∈ convexHull ℝ W, ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ W ∧
      S.card ≤ k + 1 ∧ p ∈ convexHull ℝ (S : Set (Fin d → ℝ)))
    (hsec : ∀ P : AffineSubspace ℝ (Fin d → ℝ), (P : Set (Fin d → ℝ)).Nonempty →
      Module.finrank ℝ P.direction = k → IsPreconnected (W ∩ (P : Set (Fin d → ℝ)))) :
    Convex.caratheodoryNumber W ≤ (k : ℕ) := by
  refine (Convex.caratheodoryNumber_le_coe_iff hk).mpr fun p hp ↦ ?_
  obtain ⟨S, hSW, hScard, hpS⟩ := hstep p hp
  have hSne : S.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨p, hpS⟩
  have hfin_le : k ≤ Module.finrank ℝ (Fin d → ℝ) := by
    simpa [Module.finrank_fin_fun] using hk_le
  obtain ⟨P, hSP, hP_ne, hP_dim⟩ :=
    Convex.exists_affineSubspace_finrank_eq_of_card_le hfin_le hSne hScard
  have hsub : (S : Set (Fin d → ℝ)) ⊆ W ∩ (P : Set (Fin d → ℝ)) :=
    fun _ hx ↦ ⟨hSW hx, hSP hx⟩
  have hp_inter : p ∈ convexHull ℝ (W ∩ (P : Set (Fin d → ℝ))) := convexHull_mono hsub hpS
  have hpre : IsPreconnected (W ∩ (P : Set (Fin d → ℝ))) := hsec P hP_ne hP_dim
  have hbound : Convex.caratheodoryNumber (W ∩ (P : Set (Fin d → ℝ))) ≤
      (Module.finrank ℝ P.direction : ℕ) :=
    Convex.caratheodoryNumber_le_finrank_direction_of_isPreconnected (hP_dim.symm ▸ hk)
      inter_subset_right hpre
  rw [hP_dim] at hbound
  obtain ⟨T, hTsub, hTcard, hpT⟩ := (Convex.caratheodoryNumber_le_coe_iff hk).mp hbound p hp_inter
  exact ⟨T, hTsub.trans inter_subset_left, hTcard, hpT⟩

/-- **Baseline Fenchel–Bunt bound (Section 1)**: for `1 ≤ d` and any family of bounded operators
`T : Fin d → (H →L[ℂ] H)` on a complex normed inner product space `H`,
`Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ d`. -/
theorem caratheodoryNumber_hermitianJointNumericalRange_le_dim {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ} (hd : 1 ≤ d)
    (T : Fin d → (H →L[ℂ] H)) :
    Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ (d : ℕ) := by
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hle := Convex.caratheodoryNumber_le_finrank_of_isPreconnected (hfin.symm ▸ hd)
    (isPreconnected_hermitianJointNumericalRange T)
  rwa [hfin] at hle

/-- **Main theorem Part 1 (`thm_main`)**: for `2 ≤ d` and self-adjoint bounded linear operators
`T : Fin d → (H →L[ℂ] H)` on a complex Hilbert space `H`,
`Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ d - 1`. -/
theorem caratheodoryNumber_hermitianJointNumericalRange_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} (hd : 2 ≤ d)
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j)) :
    Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ (d - 1 : ℕ) := by
  have hk : 1 ≤ d - 1 := by omega
  have hbase : Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ (d : ℕ) :=
    caratheodoryNumber_hermitianJointNumericalRange_le_dim (by omega) T
  refine card_convexHull_reduction_of_isPreconnected_section hk (by omega) ?_ ?_
  · intro p hp
    have hle : (d : ℕ) ≤ d - 1 + 1 := by omega
    obtain ⟨S, hSW, hScard, hpS⟩ :=
      (Convex.caratheodoryNumber_le_coe_iff (by omega : 1 ≤ d)).mp hbase p hp
    exact ⟨S, hSW, hScard.trans hle, hpS⟩
  · intro P hP_ne hP_dim
    exact isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one
      T hT P hP_ne (by omega)

/-- **Main theorem Part 2 (`thm_main`)**: when `3 ≤ d`, `3 ≤ Module.rank ℂ H`, and
`T : Fin d → (H →L[ℂ] H)` are self-adjoint bounded linear operators on a complex Hilbert space `H`,
`Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ d - 2`. -/
theorem caratheodoryNumber_hermitianJointNumericalRange_le_sub_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {d : ℕ} (hd : 3 ≤ d)
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j)) :
    Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ (d - 2 : ℕ) := by
  have hk : 1 ≤ d - 2 := by omega
  have hpart1 : Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ (d - 1 : ℕ) :=
    caratheodoryNumber_hermitianJointNumericalRange_le (by omega) T hT
  refine card_convexHull_reduction_of_isPreconnected_section hk (by omega) ?_ ?_
  · intro p hp
    have hle : d - 1 ≤ d - 2 + 1 := by omega
    obtain ⟨S, hSW, hScard, hpS⟩ :=
      (Convex.caratheodoryNumber_le_coe_iff (by omega : 1 ≤ d - 1)).mp hpart1 p hp
    exact ⟨S, hSW, hScard.trans hle, hpS⟩
  · intro P hP_ne hP_dim
    exact isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two
      hH T hT P hP_ne (by omega)

/-- **Toeplitz–Hausdorff convexity (`d ≤ 2`)**: for `d ≤ 2` and self-adjoint operators
`T : Fin d → (H →L[ℂ] H)` on a complex Hilbert space `H`, `hermitianJointNumericalRange T` is
convex. -/
theorem convex_hermitianJointNumericalRange_of_le_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} (hd : d ≤ 2)
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j)) :
    Convex ℝ (hermitianJointNumericalRange T) := by
  have hle_one : ∀ hd1 : 1 ≤ d,
      Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ 1 →
      Convex ℝ (hermitianJointNumericalRange T) := fun _ hle ↦
    Convex.caratheodoryNumber_eq_one_iff_convex.mp
      (le_antisymm hle (Convex.one_le_caratheodoryNumber _))
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | rfl
    · obtain rfl : d = 0 := Nat.lt_one_iff.mp hlt1
      exact Set.Subsingleton.convex (Set.subsingleton_of_subsingleton)
    · exact hle_one le_rfl
        (by simpa using caratheodoryNumber_hermitianJointNumericalRange_le_dim le_rfl T)
  · exact hle_one (by omega)
      (by simpa using caratheodoryNumber_hermitianJointNumericalRange_le le_rfl T hT)

/-- **Au-Yeung–Poon convexity (`d = 3`, `3 ≤ Module.rank ℂ H`)**: for three self-adjoint operators
`T : Fin 3 → (H →L[ℂ] H)` on a complex Hilbert space `H` with `3 ≤ Module.rank ℂ H`,
`hermitianJointNumericalRange T` is convex. -/
theorem convex_hermitianJointNumericalRange_fin_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : (3 : Cardinal) ≤ Module.rank ℂ H)
    (T : Fin 3 → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j)) :
    Convex ℝ (hermitianJointNumericalRange T) := by
  have hle : Convex.caratheodoryNumber (hermitianJointNumericalRange T) ≤ 1 := by
    simpa using caratheodoryNumber_hermitianJointNumericalRange_le_sub_two hH le_rfl T hT
  exact Convex.caratheodoryNumber_eq_one_iff_convex.mp
    (le_antisymm hle (Convex.one_le_caratheodoryNumber _))

end MainCaratheodoryBounds

section NonVacuityAndSharpness

/-- Rank-one projection onto the `k`-th coordinate basis vector in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def lpTwoRankOneProj (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  InnerProductSpace.rankOne ℂ (lp.single 2 k (1 : ℂ)) (lp.single 2 k (1 : ℂ))

/-- Definitional unfolding of `lpTwoRankOneProj`. -/
theorem lpTwoRankOneProj_def (k : ℕ) :
    lpTwoRankOneProj k =
      InnerProductSpace.rankOne ℂ (lp.single 2 k (1 : ℂ)) (lp.single 2 k (1 : ℂ)) :=
  rfl

/-- Evaluation of `lpTwoRankOneProj` on a vector in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp, grind =]
theorem lpTwoRankOneProj_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoRankOneProj k x = ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), x⟫_ℂ •
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) :=
  rfl

/-- Every coordinate rank-one projection `lpTwoRankOneProj k` is self-adjoint on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_lpTwoRankOneProj (k : ℕ) : IsSelfAdjoint (lpTwoRankOneProj k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪lpTwoRankOneProj k x, y⟫_ℂ = ⟪x, lpTwoRankOneProj k y⟫_ℂ
  simp only [lpTwoRankOneProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- Quadratic form of `lpTwoRankOneProj k` on the `m`-th standard basis vector equals `1` if
`k = m` and `0` otherwise. -/
theorem inner_lpTwoRankOneProj_single (k m : ℕ) :
    ⟪lpTwoRankOneProj k (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ)),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ)⟫_ℂ = if k = m then (1 : ℂ) else 0 := by
  have hk_inner (u : lp (fun _ : ℕ ↦ ℂ) 2) :
      ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), u⟫_ℂ = u k := by
    rw [lp.inner_eq_tsum]
    have hterm : (fun n : ℕ ↦
        ⟪(lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) n, u n⟫_ℂ) =
        fun n ↦ if n = k then u k else 0 := by
      ext n
      by_cases hn : n = k
      · subst hn; simp [lp.single_apply]
      · simp [lp.single_apply, hn]
    rw [hterm, tsum_ite_eq]
  rw [lpTwoRankOneProj_apply, inner_smul_left, hk_inner]
  by_cases hkm : k = m
  · subst hkm; simp [lp.single_apply]
  · simp [lp.single_apply, hkm]

/-- **Joint intended-domain non-vacuity on an infinite-dimensional Hilbert space**: on
`H = lp (fun _ : ℕ ↦ ℂ) 2`, the three coordinate rank-one projections
`fun j : Fin 3 ↦ lpTwoRankOneProj j.1` satisfy every hypothesis of
`caratheodoryNumber_hermitianJointNumericalRange_le_sub_two` simultaneously while
`¬ FiniteDimensional ℂ H`, and their joint numerical range contains the three standard basis
vectors of `ℝ³`, is convex, and has Carathéodory number `1`. -/
theorem infiniteDim_hermitianJointNumericalRange_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let T : Fin 3 → (H →L[ℂ] H) := fun j ↦ lpTwoRankOneProj j.1
    ¬ FiniteDimensional ℂ H ∧
    (3 : Cardinal) ≤ Module.rank ℂ H ∧
    (∀ j, IsSelfAdjoint (T j)) ∧
    Convex ℝ (hermitianJointNumericalRange T) ∧
    Convex.caratheodoryNumber (hermitianJointNumericalRange T) = 1 ∧
    ∀ m : Fin 3, Pi.single m (1 : ℝ) ∈ hermitianJointNumericalRange T := by
  intro H T
  have hnotfin : ¬ FiniteDimensional ℂ H := by
    convert PaperLib.ContinuousLinearMap.not_finiteDimensional_lp_two_complex
  have hrank : (3 : Cardinal) ≤ Module.rank ℂ H := by convert three_le_rank_lp_two_complex
  have hsa : ∀ j, IsSelfAdjoint (T j) := fun j ↦ isSelfAdjoint_lpTwoRankOneProj j.1
  have hconv : Convex ℝ (hermitianJointNumericalRange T) :=
    convex_hermitianJointNumericalRange_fin_three hrank T hsa
  refine ⟨hnotfin, hrank, hsa, hconv,
    Convex.caratheodoryNumber_eq_one_iff_convex.mpr hconv, fun m ↦ ?_⟩
  have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 m.1 (1 : ℂ)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]
    simp
  refine mem_hermitianJointNumericalRange_iff.mpr
    ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 m.1 (1 : ℂ), hnorm, fun j ↦ ?_⟩
  have hval : ⟪T j (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m.1 (1 : ℂ)),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 m.1 (1 : ℂ)⟫_ℂ = if j.1 = m.1 then (1 : ℂ) else 0 :=
    inner_lpTwoRankOneProj_single j.1 m.1
  rw [hval]
  by_cases hjm : j = m
  · subst hjm; simp
  · have hne : j.1 ≠ m.1 := fun heq ↦ hjm (Fin.ext heq)
    simp [hjm, hne]

/-- **Sharpness of `thm_main` at `d = 3` and necessity of `3 ≤ Module.rank ℂ H`**: for the three
`2 × 2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` (complex rank `2`), all operators are
self-adjoint and `caratheodoryNumber (hermitianJointNumericalRange pauliFinTwoOperators) = 2`,
attaining the `d - 1` bound of `caratheodoryNumber_hermitianJointNumericalRange_le` strictly above
the `d - 2 = 1` bound of `caratheodoryNumber_hermitianJointNumericalRange_le_sub_two`. -/
theorem caratheodoryNumber_pauliFinTwoOperators :
    (∀ j, IsSelfAdjoint (pauliFinTwoOperators j)) ∧
    Convex.caratheodoryNumber (hermitianJointNumericalRange pauliFinTwoOperators) = (2 : ℕ) := by
  have hsa : ∀ j, IsSelfAdjoint (pauliFinTwoOperators j) := isSelfAdjoint_pauliFinTwoOperators
  have hle : Convex.caratheodoryNumber (hermitianJointNumericalRange pauliFinTwoOperators) ≤
      (2 : ℕ) :=
    caratheodoryNumber_hermitianJointNumericalRange_le (by omega) pauliFinTwoOperators hsa
  have hnot1 :
      Convex.caratheodoryNumber (hermitianJointNumericalRange pauliFinTwoOperators) ≠ 1 := by
    intro h1
    have hconv := Convex.caratheodoryNumber_eq_one_iff_convex.mp h1
    rw [pauliFinTwoOperators_def, hermitianJointNumericalRange_toEuclideanCLM,
      pauliFinTwoMatrices_def] at hconv
    exact Matrix.not_convex_hermitianJointNumericalRange_pauli_fin_two.2 hconv
  have hge1 := Convex.one_le_caratheodoryNumber
    (hermitianJointNumericalRange pauliFinTwoOperators)
  refine ⟨hsa, le_antisymm hle ?_⟩
  cases hval : Convex.caratheodoryNumber (hermitianJointNumericalRange pauliFinTwoOperators) with
  | top => simp [hval] at hle
  | coe n =>
    rw [hval] at hge1 hnot1 hle
    have hn_ge1 : 1 ≤ n := Nat.cast_le.mp hge1
    have hn_le2 : n ≤ 2 := Nat.cast_le.mp hle
    have hn_ne1 : n ≠ 1 := fun h ↦ hnot1 (by simp [h])
    have hn_eq2 : n = 2 := by omega
    simp [hn_eq2]

end NonVacuityAndSharpness

end Papers.arxiv_2409_04444
