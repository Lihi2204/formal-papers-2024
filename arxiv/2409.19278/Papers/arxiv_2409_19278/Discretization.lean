module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Explicit construction of recurrent neural networks effectively approximating discrete
   dynamical systems", arXiv:2409.19278 (v1), https://arxiv.org/abs/2409.19278. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.PolynomialZeroSet
public import Papers.arxiv_2409_19278.Defs

/-!
# Range Discretization, Non-Degenerate Grids, and Right-Tie-Breaking Quantization

Formalizes Section 2 (lines 169–228) of Nakayama--Yoneda (`arXiv:2409.19278v1`):

- Proposition 1 (`exists_closed_null_nondegen_grid`): there exists a
  closed subset $Z \subseteq [-1, 1]^K$ of Lebesgue measure zero outside which every coordinate
  $a_i$ is nonzero and $\sum_{\ell=1}^L a_{k'_\ell} / a_{k_\ell} \ne L$ for all distinct
  multi-indices $(k_1, \dots, k_L) \ne (k'_1, \dots, k'_L)$.
- `exists_validGrid`: existence of `ValidGrid L y K δ` for every $L \ge 1$, $K \ge 1$, and
  covering radius $\delta > 1 / K$ (in particular $\delta = C / K$ for every $C > 1$).
- `ValidGrid.quantize` and `ValidGrid.quantizeSeries`: right-tie-breaking nearest-neighbor
  quantization $\bar{y}_K(t) = \argmin_a |y(t) - (a - 0)|$ (`\eqref{discrete}`), proving both its
  exact tie-breaking `argmin` characterization (`ValidGrid.quantize_isRightArgmin`) and its literal
  $\varepsilon \to 0^+$ strict minimizer property (`ValidGrid.quantize_isStrictLimitArgmin`),
  coordinate and delay-vector bounds, and local constancy away from grid midpoints.

## Source correspondence

- `main.tex` Section 2 (lines 169–199,
  `\eqref{adjustemt of initial data}`): `exists_validGrid`.
- `main.tex` Section 2, Proposition 1 (`\label{discrete-range}`,
  lines 207–223): `exists_closed_null_nondegen_grid`.
- `main.tex` Section 2, eq. `\eqref{discrete}` (lines 224–228):
  `ValidGrid.quantize`, `ValidGrid.quantizeSeries`, `ValidGrid.quantize_isRightArgmin`,
  `ValidGrid.quantize_isStrictLimitArgmin`, `ValidGrid.abs_quantize_sub_le`,
  `ValidGrid.norm_delayVec_sub_quantizeSeries_le`, `ValidGrid.quantize_eq_of_not_midpoint`.

## Formalization Notes

In `arXiv:2409.19278v1` lines 186–187, the third grid condition bounds full Voronoi cell widths
(which sum identically to $2$) by $\le C / K$ for $C$ slightly larger than $1$; this is impossible
for $1 < C < 2$ (formalized in `Errata.lean` and `README.md#formalization-notes`). Replacing
cell widths by the sharp covering radius (half-cell widths $\le C / K$) yields `exists_validGrid`
and $|\bar{y}_K(t) - y(t)| \le C / K$ for every $K \ge 1$ and $C > 1$, preserving Theorem 1
verbatim.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2409_19278

section NonDegeneratePoly

private noncomputable def pairDiffPoly (L K : ℕ) (k k' : Fin L → Fin K) :
    MvPolynomial (Fin K) ℝ :=
  (∑ l : Fin L, MvPolynomial.X (k' l) *
      ∏ m ∈ Finset.univ.erase l, MvPolynomial.X (k m)) -
    MvPolynomial.C (L : ℝ) * ∏ m : Fin L, MvPolynomial.X (k m)

private lemma coeff_prod_X_eq_one {L K : ℕ} (k : Fin L → Fin K) :
    (∏ m : Fin L, (MvPolynomial.X (k m) : MvPolynomial (Fin K) ℝ)).coeff
      (∑ m : Fin L, Finsupp.single (k m) 1) = 1 := by
  have hprod :
      (∏ m : Fin L, (MvPolynomial.X (k m) : MvPolynomial (Fin K) ℝ)) =
        MvPolynomial.monomial (∑ m : Fin L, Finsupp.single (k m) 1) 1 := by
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.coeff_monomial]
  simp

private lemma coeff_single_prod_erase_eq_ite {L K : ℕ} (k k' : Fin L → Fin K) (l : Fin L) :
    ((MvPolynomial.X (k' l) : MvPolynomial (Fin K) ℝ) *
        ∏ m ∈ Finset.univ.erase l, MvPolynomial.X (k m)).coeff
      (∑ m : Fin L, Finsupp.single (k m) 1) =
      if k' l = k l then 1 else 0 := by
  let d0 : Fin K →₀ ℕ := ∑ m : Fin L, Finsupp.single (k m) 1
  let dl : Fin K →₀ ℕ :=
    Finsupp.single (k' l) 1 + ∑ m ∈ Finset.univ.erase l, Finsupp.single (k m) 1
  have hprod :
      ((MvPolynomial.X (k' l) : MvPolynomial (Fin K) ℝ) *
        ∏ m ∈ Finset.univ.erase l, MvPolynomial.X (k m)) =
        MvPolynomial.monomial dl 1 := by
    have herase :
        (∏ m ∈ Finset.univ.erase l, (MvPolynomial.X (k m) : MvPolynomial (Fin K) ℝ)) =
          MvPolynomial.monomial (∑ m ∈ Finset.univ.erase l, Finsupp.single (k m) 1) 1 := by
      induction (Finset.univ.erase l) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
    rw [herase, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.coeff_monomial]
  have hiff : dl = d0 ↔ k' l = k l := by
    have hd0 :
        d0 = Finsupp.single (k l) 1 + ∑ m ∈ Finset.univ.erase l, Finsupp.single (k m) 1 := by
      symm
      exact Finset.add_sum_erase Finset.univ (fun m ↦ Finsupp.single (k m) 1) (Finset.mem_univ l)
    constructor
    · intro hdl
      rw [hd0] at hdl
      have hsing : Finsupp.single (k' l) 1 = Finsupp.single (k l) 1 := add_right_cancel hdl
      have heval := congrArg (fun f : Fin K →₀ ℕ ↦ f (k' l)) hsing
      simp only [Finsupp.single_eq_same, Finsupp.single_apply] at heval
      split_ifs at heval with hkl
      exact hkl.symm
    · intro hkl
      simp only [dl, hd0, hkl]
  by_cases hkl : k' l = k l
  · simp [d0, hiff.mpr hkl, hkl]
  · simp [d0, mt hiff.mp hkl, hkl]

private lemma pairDiffPoly_ne_zero {L K : ℕ} {k k' : Fin L → Fin K} (hkk' : k ≠ k') :
    pairDiffPoly L K k k' ≠ 0 := by
  intro hzero
  let d0 : Fin K →₀ ℕ := ∑ m : Fin L, Finsupp.single (k m) 1
  have hcoeff := congrArg (fun p : MvPolynomial (Fin K) ℝ ↦ p.coeff d0) hzero
  have hsum_apply :
      (∑ i : Fin L, ((MvPolynomial.X (k' i) : MvPolynomial (Fin K) ℝ) *
          ∏ m ∈ Finset.univ.erase i, MvPolynomial.X (k m)).coeff) d0 =
        ∑ i : Fin L, ((MvPolynomial.X (k' i) : MvPolynomial (Fin K) ℝ) *
          ∏ m ∈ Finset.univ.erase i, MvPolynomial.X (k m)).coeff d0 := by
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [pairDiffPoly, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, AddMonoidAlgebra.coeff_sum,
    hsum_apply, MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  simp only [d0, coeff_prod_X_eq_one, coeff_single_prod_erase_eq_ite, mul_one] at hcoeff
  have hsum :
      (∑ l : Fin L, if k' l = k l then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun l : Fin L ↦ k' l = k l)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, ← sub_eq_add_neg, sub_eq_zero] at hcoeff
  have hcard_eq : (Finset.univ.filter (fun l : Fin L ↦ k' l = k l)).card = L :=
    Nat.cast_injective hcoeff
  obtain ⟨l0, hl0⟩ := Function.ne_iff.mp hkk'
  have hsub :
      Finset.univ.filter (fun l : Fin L ↦ k' l = k l) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro huniv
    have hmem := huniv (Finset.mem_univ l0)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hl0 hmem.symm
  have hlt := Finset.card_lt_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  omega

private noncomputable def nondegenGridPoly (L K : ℕ) : MvPolynomial (Fin K) ℝ :=
  (∏ i : Fin K, MvPolynomial.X i) *
    ∏ p ∈ Finset.univ.filter (fun q : (Fin L → Fin K) × (Fin L → Fin K) ↦ q.1 ≠ q.2),
      pairDiffPoly L K p.1 p.2

private lemma nondegenGridPoly_ne_zero (L K : ℕ) : nondegenGridPoly L K ≠ 0 := by
  unfold nondegenGridPoly
  refine mul_ne_zero ?_ ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
  · refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact pairDiffPoly_ne_zero hp

private lemma eval_nondegenGridPoly_ne_zero_iff {L K : ℕ} (a : Fin K → ℝ) :
    MvPolynomial.eval a (nondegenGridPoly L K) ≠ 0 ↔
      (∀ i : Fin K, a i ≠ 0) ∧
        ∀ k k' : Fin L → Fin K, k ≠ k' →
          MvPolynomial.eval a (pairDiffPoly L K k k') ≠ 0 := by
  simp only [nondegenGridPoly, map_mul, map_prod, MvPolynomial.eval_X, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h k k' hkk'
    exact h (k, k') ⟨trivial, hkk'⟩
  · intro h p hp
    exact h p.1 p.2 hp.2

private lemma eval_pairDiffPoly_eq {L K : ℕ} (a : Fin K → ℝ) (ha : ∀ i : Fin K, a i ≠ 0)
    (k k' : Fin L → Fin K) :
    MvPolynomial.eval a (pairDiffPoly L K k k') =
      (∏ m : Fin L, a (k m)) * (∑ l : Fin L, a (k' l) / a (k l) - (L : ℝ)) := by
  simp only [pairDiffPoly, map_sub, map_sum, map_mul, map_prod, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  have hterm :
      ∀ l : Fin L,
        a (k' l) * (∏ m ∈ Finset.univ.erase l, a (k m)) =
          (∏ m : Fin L, a (k m)) * (a (k' l) / a (k l)) := by
    intro l
    have hmul := Finset.mul_prod_erase Finset.univ (fun m ↦ a (k m)) (Finset.mem_univ l)
    rw [← hmul]
    have hak : a (k l) ≠ 0 := ha (k l)
    field_simp [hak]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end NonDegeneratePoly

/-- **Proposition 1**: For any $L, K \in \mathbb{N}$, there exists a
closed subset $Z \subseteq [-1, 1]^K$ of Lebesgue measure zero such that for every
$a \in [-1, 1]^K \setminus Z$, every coordinate $a_i$ is nonzero and
$\sum_{\ell=1}^L a_{k'_\ell} / a_{k_\ell} \ne L$ whenever
$(k_1, \dots, k_L) \ne (k'_1, \dots, k'_L)$. -/
theorem exists_closed_null_nondegen_grid (L K : ℕ) :
    ∃ Z : Set (Fin K → ℝ),
      IsClosed Z ∧
      Z ⊆ Set.pi univ (fun _ : Fin K ↦ Icc (-1 : ℝ) 1) ∧
      volume Z = 0 ∧
      ∀ a : Fin K → ℝ, (∀ i : Fin K, a i ∈ Icc (-1 : ℝ) 1) → a ∉ Z →
        (∀ i : Fin K, a i ≠ 0) ∧
          ∀ k k' : Fin L → Fin K, k ≠ k' →
            ∑ l : Fin L, a (k' l) / a (k l) ≠ (L : ℝ) := by
  let cube : Set (Fin K → ℝ) := Set.pi univ (fun _ : Fin K ↦ Icc (-1 : ℝ) 1)
  let Z : Set (Fin K → ℝ) := {a | MvPolynomial.eval a (nondegenGridPoly L K) = 0} ∩ cube
  refine ⟨Z, ?_, inter_subset_right, ?_, ?_⟩
  · exact (MvPolynomial.isClosed_zeroLocus_real (nondegenGridPoly L K)).inter
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  · exact measure_mono_null inter_subset_left
      (MvPolynomial.volume_zeroLocus_eq_zero (nondegenGridPoly_ne_zero L K))
  · intro a haCube haNotZ
    have heval_ne : MvPolynomial.eval a (nondegenGridPoly L K) ≠ 0 := by
      intro h0
      exact haNotZ ⟨h0, fun i _ ↦ haCube i⟩
    obtain ⟨ha0, hpair⟩ := (eval_nondegenGridPoly_ne_zero_iff a).mp heval_ne
    refine ⟨ha0, fun k k' hkk' ↦ ?_⟩
    have hp := hpair k k' hkk'
    rw [eval_pairDiffPoly_eq a ha0 k k', mul_ne_zero_iff, sub_ne_zero] at hp
    exact hp.2

private noncomputable def midpointAvoidPoly (L K : ℕ) (y : ℤ → ℝ) : MvPolynomial (Fin K) ℝ :=
  ∏ t ∈ Finset.Icc (-(L : ℤ) + 1) 0,
    ∏ k : Fin (K - 1),
      (MvPolynomial.X ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩ +
        MvPolynomial.X ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
        MvPolynomial.C (2 * y t))

private lemma midpointAvoidPoly_ne_zero (L K : ℕ) (y : ℤ → ℝ) :
    midpointAvoidPoly L K y ≠ 0 := by
  unfold midpointAvoidPoly
  refine Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  intro hzero
  let idx0 : Fin K := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩
  let idx1 : Fin K := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
  have hcoeff :=
    congrArg (fun p : MvPolynomial (Fin K) ℝ ↦ p.coeff (Finsupp.single idx0 1)) hzero
  have hne_idx : idx1 ≠ idx0 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [idx0, idx1] at hval
    omega
  have hsing_ne : Finsupp.single idx1 1 ≠ Finsupp.single idx0 1 := by
    intro hsing
    have heval := congrArg (fun f : Fin K →₀ ℕ ↦ f idx1) hsing
    simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne_idx.symm, ↓reduceIte] at heval
    omega
  have hsing_nz : Finsupp.single idx0 1 ≠ 0 := Finsupp.single_ne_zero.mpr Nat.one_ne_zero
  simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C_of_ne_zero hsing_nz, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  split_ifs at hcoeff with h1
  · norm_num at hcoeff
  · exact False.elim (h1 rfl)

/-- Existence of a valid $K$-point grid `ValidGrid L y K δ` for every $L \in \mathbb{N}$,
$K \ge 1$, and covering radius $\delta > 1 / K$ (in particular, $\delta = C / K$ for every
$C > 1$). -/
theorem exists_validGrid (L : ℕ) (y : ℤ → ℝ) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ : 1 / (K : ℝ) < δ) :
    Nonempty (ValidGrid L y K δ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let c : Fin K → ℝ := fun k ↦ -1 + (2 * (k.1 : ℝ) + 1) / (K : ℝ)
  let η : ℝ := min (1 / (2 * (K : ℝ))) (δ - 1 / (K : ℝ))
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  have hη_le1 : η ≤ 1 / (2 * (K : ℝ)) := min_le_left _ _
  have hη_le2 : η ≤ δ - 1 / (K : ℝ) := min_le_right _ _
  let P : MvPolynomial (Fin K) ℝ := nondegenGridPoly L K * midpointAvoidPoly L K y
  have hP : P ≠ 0 := mul_ne_zero (nondegenGridPoly_ne_zero L K) (midpointAvoidPoly_ne_zero L K y)
  obtain ⟨a, ha_box, ha_ne⟩ :=
    MvPolynomial.exists_mem_Ioo_eval_ne_zero hP (a := fun k ↦ c k - η) (b := fun k ↦ c k + η)
      (fun k ↦ by linarith)
  have ha_step : ∀ (k : Fin K) (hk : k.1 + 1 < K), a k < a ⟨k.1 + 1, hk⟩ := by
    intro k hk
    have h1 : a k < c k + η := (ha_box k).2
    have h2 : c ⟨k.1 + 1, hk⟩ - η < a ⟨k.1 + 1, hk⟩ := (ha_box ⟨k.1 + 1, hk⟩).1
    have hdiff : c ⟨k.1 + 1, hk⟩ - c k = 2 / (K : ℝ) := by
      simp only [c, Nat.cast_add, Nat.cast_one]
      ring
    have h2η : 2 * η ≤ 1 / (K : ℝ) := by
      calc
        2 * η ≤ 2 * (1 / (2 * (K : ℝ))) := by linarith
        _ = 1 / (K : ℝ) := by field_simp [ne_of_gt hKpos]
    have h12 : 1 / (K : ℝ) < 2 / (K : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hKpos
    linarith
  have ha_mono : StrictMono a := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
        have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]
        exact ha_step i (by omega)
    | succ d ih =>
        let mid : Fin K := ⟨i.1 + d + 1, by omega⟩
        have himid : i < mid := Fin.lt_def.mpr (by dsimp [mid]; omega)
        have hmid_eq : mid.1 = i.1 + d + 1 := rfl
        have hj_eq : j = ⟨mid.1 + 1, by dsimp [mid]; omega⟩ := Fin.ext (by dsimp [mid]; omega)
        rw [hj_eq]
        exact lt_trans (ih himid hmid_eq) (ha_step mid (by dsimp [mid]; omega))
  have ha_eval :
      MvPolynomial.eval a (nondegenGridPoly L K) ≠ 0 ∧
        MvPolynomial.eval a (midpointAvoidPoly L K y) ≠ 0 := by
    simpa [P, map_mul, mul_ne_zero_iff] using ha_ne
  obtain ⟨ha0, hpair⟩ := (eval_nondegenGridPoly_ne_zero_iff a).mp ha_eval.1
  have hη1 : η < 1 / (K : ℝ) := by
    have h12 : 1 / (2 * (K : ℝ)) < 1 / (K : ℝ) := by
      apply div_lt_div_of_pos_left one_pos (by positivity)
      linarith
    linarith
  have hc0 : c ⟨0, hK⟩ = -1 + 1 / (K : ℝ) := by
    simp only [c, Nat.cast_zero, mul_zero, zero_add]
  have hK1_lt : K - 1 < K := Nat.sub_lt hK Nat.zero_lt_one
  have hcK : c ⟨K - 1, hK1_lt⟩ = 1 - 1 / (K : ℝ) := by
    simp only [c]
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - (1 : ℕ) := Nat.cast_sub hK
    rw [hcast]
    push_cast
    field_simp [ne_of_gt hKpos]
    ring
  refine ⟨{
    pts := a
    gt_neg_one := fun k ↦ by
      have hk0 : a ⟨0, hK⟩ ≤ a k := ha_mono.monotone (Fin.le_def.mpr (Nat.zero_le k.1))
      have h0 : c ⟨0, hK⟩ - η < a ⟨0, hK⟩ := (ha_box ⟨0, hK⟩).1
      linarith
    lt_one := fun k ↦ by
      have hkK : a k ≤ a ⟨K - 1, hK1_lt⟩ :=
        ha_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))
      have hK1 : a ⟨K - 1, hK1_lt⟩ < c ⟨K - 1, hK1_lt⟩ + η := (ha_box ⟨K - 1, hK1_lt⟩).2
      linarith
    strictMono := ha_mono
    ne_zero := ha0
    sum_div_ne := fun k k' hkk' ↦ by
      have hp := hpair k k' hkk'
      rw [eval_pairDiffPoly_eq a ha0 k k', mul_ne_zero_iff, sub_ne_zero] at hp
      exact hp.2
    left_radius := fun _ ↦ by
      have h0 : a ⟨0, hK⟩ < c ⟨0, hK⟩ + η := (ha_box ⟨0, hK⟩).2
      linarith
    mid_radius := fun k ↦ by
      let k0 : Fin K := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩
      let k1 : Fin K := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
      have hhi : a k1 < c k1 + η := (ha_box k1).2
      have hlo : c k0 - η < a k0 := (ha_box k0).1
      have hcdiff : (c k1 - c k0) / 2 = 1 / (K : ℝ) := by
        simp only [c, k0, k1, Nat.cast_add, Nat.cast_one]
        field_simp [ne_of_gt hKpos]
        ring
      linarith
    right_radius := fun _ ↦ by
      have hK1 : c ⟨K - 1, hK1_lt⟩ - η < a ⟨K - 1, hK1_lt⟩ := (ha_box ⟨K - 1, hK1_lt⟩).1
      linarith
    not_midpoint := fun t ht k heq ↦ by
      have hmp := ha_eval.2
      simp only [midpointAvoidPoly, map_prod, map_sub, map_add, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Finset.prod_ne_zero_iff, Finset.mem_Icc, Finset.mem_univ,
        true_implies] at hmp
      apply hmp t ht k
      linarith
  }⟩

section Quantization

/-- Predicate identifying the right-tie-breaking nearest grid cell index $k \in \{0, \dots, K - 1\}$
for a real value $x \in \mathbb{R}$, matching $\argmin_a |x - (a - 0)|$ in eq. `\eqref{discrete}`:
$k$ is the smallest index with $x < (a_k^K + a_{k+1}^K) / 2$ (or $k = K - 1$). -/
private def InQuantizeCell {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ} (G : ValidGrid L y K δ)
    (x : ℝ) (j : ℕ) : Prop :=
  ∃ hj : j < K, ∀ hlt : j + 1 < K,
    x < (G.pts ⟨j, hj⟩ + G.pts ⟨j + 1, hlt⟩) / 2

private lemma exists_inQuantizeCell {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ} (G : ValidGrid L y K δ)
    (hK : 1 ≤ K) (x : ℝ) :
    ∃ j : ℕ, InQuantizeCell G x j :=
  ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one, fun hlt ↦ False.elim (by omega)⟩

/-- Index $k \in \{0, \dots, K - 1\}$ of the right-tie-breaking nearest grid node $a_k^K$ to
$x \in \mathbb{R}$ (`eq. \eqref{discrete}`). -/
noncomputable def ValidGrid.quantizeIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) : Fin K := by
  classical
  exact ⟨Nat.find (exists_inQuantizeCell G hK x),
    (Nat.find_spec (exists_inQuantizeCell G hK x)).1⟩

/-- Right-tie-breaking nearest grid node $\bar{x} = \argmin_{a \in \{a_k^K\}} |x - (a - 0)|$
(`eq. \eqref{discrete}`). -/
@[expose] noncomputable def ValidGrid.quantize {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) : ℝ :=
  G.pts (G.quantizeIdx hK x)

/-- Quantized training time series $\bar{y}_K(t)$ (`eq. \eqref{discrete}`). -/
@[expose] noncomputable def ValidGrid.quantizeSeries {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (t : ℤ) : ℝ :=
  G.quantize hK (y t)

/-- Definitional formula for `ValidGrid.quantize`. -/
lemma ValidGrid.quantize_def {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) :
    G.quantize hK x = G.pts (G.quantizeIdx hK x) :=
  rfl

/-- Evaluation formula for `ValidGrid.quantizeSeries`. -/
@[simp]
lemma ValidGrid.quantizeSeries_apply {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (t : ℤ) :
    G.quantizeSeries hK t = G.quantize hK (y t) :=
  rfl

/-- Every quantized value $\bar{y}_K(t)$ belongs to $[-1, 1]$. -/
lemma ValidGrid.quantize_mem_Icc {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) :
    G.quantize hK x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_of_lt (G.gt_neg_one _), le_of_lt (G.lt_one _)⟩

/-- Strict upper midpoint bound at `k = G.quantizeIdx hK x`: if $k + 1 < K$, then
$x < (a_k^K + a_{k+1}^K) / 2$. -/
lemma ValidGrid.lt_upper_midpoint_quantizeIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ)
    (hlt : (G.quantizeIdx hK x).1 + 1 < K) :
    x < (G.pts (G.quantizeIdx hK x) + G.pts ⟨(G.quantizeIdx hK x).1 + 1, hlt⟩) / 2 := by
  classical
  exact (Nat.find_spec (exists_inQuantizeCell G hK x)).2 hlt

/-- Lower midpoint bound at `k = G.quantizeIdx hK x`: for every $j < k$,
$(a_j^K + a_{j+1}^K) / 2 \le x$. -/
lemma ValidGrid.lower_midpoint_le_quantizeIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) {j : ℕ}
    (hj : j < (G.quantizeIdx hK x).1) :
    (G.pts ⟨j, by omega⟩ + G.pts ⟨j + 1, by omega⟩) / 2 ≤ x := by
  classical
  have hnot : ¬ InQuantizeCell G x j := Nat.find_min (exists_inQuantizeCell G hK x) hj
  simp only [InQuantizeCell, not_exists, not_forall, not_lt] at hnot
  obtain ⟨_, hge⟩ := hnot (Nat.lt_trans hj (G.quantizeIdx hK x).2)
  exact hge

/-- Exact right-tie-breaking `argmin` property of `G.quantize hK x` (`eq. \eqref{discrete}`):
for every grid node $a_j^K$, $|x - \bar{x}| \le |x - a_j^K|$, and in case of equality
$a_j^K \le \bar{x}$ (breaking midpoint ties toward the larger node, matching
$|x - (a - \varepsilon)|$ as $\varepsilon \to 0^+$). -/
theorem ValidGrid.quantize_isRightArgmin {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) (j : Fin K) :
    |x - G.quantize hK x| ≤ |x - G.pts j| ∧
      (|x - G.quantize hK x| = |x - G.pts j| → G.pts j ≤ G.quantize hK x) := by
  let k : Fin K := G.quantizeIdx hK x
  rcases lt_trichotomy j k with hjk | heq | hkj
  · have hkm1_lt : k.1 - 1 < k.1 :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hjk) Nat.zero_lt_one
    have hmid :
        (G.pts ⟨k.1 - 1, by omega⟩ + G.pts k) / 2 ≤ x := by
      have h := G.lower_midpoint_le_quantizeIdx hK x hkm1_lt
      have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    have hj_le : G.pts j ≤ G.pts ⟨k.1 - 1, by omega⟩ :=
      G.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))
    have hlt_pt : G.pts j < G.pts k := G.strictMono hjk
    have habs : |x - G.pts k| ≤ |x - G.pts j| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (x - G.pts j), neg_le_abs (x - G.pts j)]
    exact ⟨habs, fun _ ↦ le_of_lt hlt_pt⟩
  · rw [ValidGrid.quantize, heq]
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  · have hltK : k.1 + 1 < K := by omega
    have hmid : x < (G.pts k + G.pts ⟨k.1 + 1, hltK⟩) / 2 :=
      G.lt_upper_midpoint_quantizeIdx hK x hltK
    have hstep : G.pts ⟨k.1 + 1, hltK⟩ ≤ G.pts j :=
      G.strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hkj))
    have hlt_pt : G.pts k < G.pts j := G.strictMono hkj
    have habs : |x - G.pts k| < |x - G.pts j| := by
      rw [abs_lt]
      constructor <;> linarith [le_abs_self (x - G.pts j), neg_le_abs (x - G.pts j)]
    exact ⟨le_of_lt habs, fun heq' ↦ False.elim ((ne_of_lt habs) heq')⟩

/-- Literal infinitesimal-shift `argmin` characterization of `G.quantize hK x`
(`eq. \eqref{discrete}`, lines 226–228): there exists $\varepsilon_0 > 0$ such that for every
$0 < \varepsilon < \varepsilon_0$ and every grid index $j \ne \mathrm{quantizeIdx}(x)$,
$|x - (\bar{x} - \varepsilon)| < |x - (a_j^K - \varepsilon)|$. -/
theorem ValidGrid.quantize_isStrictLimitArgmin {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (x : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ j : Fin K, j ≠ G.quantizeIdx hK x →
      |x - (G.quantize hK x - ε)| < |x - (G.pts j - ε)| := by
  let k : Fin K := G.quantizeIdx hK x
  by_cases hkK : k.1 + 1 < K
  · let ε₀ : ℝ := (G.pts k + G.pts ⟨k.1 + 1, hkK⟩) / 2 - x
    have hε₀_pos : 0 < ε₀ := sub_pos.mpr (G.lt_upper_midpoint_quantizeIdx hK x hkK)
    refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt j hjk_ne ↦ ?_⟩
    rcases lt_or_gt_of_ne hjk_ne with hjk | hkj
    · have hkm1_lt : k.1 - 1 < k.1 :=
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hjk) Nat.zero_lt_one
      have hmid : (G.pts ⟨k.1 - 1, by omega⟩ + G.pts k) / 2 ≤ x := by
        have h := G.lower_midpoint_le_quantizeIdx hK x hkm1_lt
        have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
        rwa [hidx] at h
      have hj_le : G.pts j ≤ G.pts ⟨k.1 - 1, by omega⟩ :=
        G.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))
      have hlt_pt : G.pts j < G.pts k := G.strictMono hjk
      have hrhs_pos : 0 < x - (G.pts j - ε) := by linarith
      rw [ValidGrid.quantize, abs_of_pos hrhs_pos, abs_lt]
      constructor <;> linarith
    · have hstep : G.pts ⟨k.1 + 1, hkK⟩ ≤ G.pts j :=
        G.strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hkj))
      have hlt_pt : G.pts k < G.pts j := G.strictMono hkj
      have hrhs_neg : x - (G.pts j - ε) < 0 := by dsimp [ε₀] at hε_lt; linarith
      rw [ValidGrid.quantize, abs_of_neg hrhs_neg, abs_lt]
      dsimp [ε₀] at hε_lt
      constructor <;> linarith
  · refine ⟨1, zero_lt_one, fun ε hε_pos _ j hjk_ne ↦ ?_⟩
    have hjk : j < k := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hjk_ne
    have hkm1_lt : k.1 - 1 < k.1 :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hjk) Nat.zero_lt_one
    have hmid : (G.pts ⟨k.1 - 1, by omega⟩ + G.pts k) / 2 ≤ x := by
      have h := G.lower_midpoint_le_quantizeIdx hK x hkm1_lt
      have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    have hj_le : G.pts j ≤ G.pts ⟨k.1 - 1, by omega⟩ :=
      G.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))
    have hlt_pt : G.pts j < G.pts k := G.strictMono hjk
    have hrhs_pos : 0 < x - (G.pts j - ε) := by linarith
    rw [ValidGrid.quantize, abs_of_pos hrhs_pos, abs_lt]
    constructor <;> linarith

/-- Coordinate approximation bound: for every $1 \le K$ and any $x \in [-1, 1]$,
$|G.\mathrm{quantize}\ hK\ x - x| \le \delta$. -/
theorem ValidGrid.abs_quantize_sub_le {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |G.quantize hK x - x| ≤ δ := by
  let k : Fin K := G.quantizeIdx hK x
  have hval : G.quantize hK x = G.pts k := rfl
  rw [hval, abs_le]
  constructor
  · by_cases hkK : k.1 + 1 < K
    · have hupper : x < (G.pts k + G.pts ⟨k.1 + 1, hkK⟩) / 2 :=
        G.lt_upper_midpoint_quantizeIdx hK x hkK
      have hrad := G.mid_radius ⟨k.1, Nat.lt_sub_of_add_lt hkK⟩
      have h0 :
          (⟨k.1, Nat.lt_of_lt_of_le (Nat.lt_sub_of_add_lt hkK) (Nat.sub_le _ _)⟩ : Fin K) = k :=
        Fin.ext rfl
      have h1 : (⟨k.1 + 1, Nat.add_lt_of_lt_sub (Nat.lt_sub_of_add_lt hkK)⟩ : Fin K) =
          ⟨k.1 + 1, hkK⟩ := Fin.ext rfl
      rw [h0, h1] at hrad
      linarith
    · have hk_eq : k = ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hrad := G.right_radius hK
      rw [hk_eq]
      linarith [hx.2]
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk_eq : k = ⟨0, hK⟩ := Fin.ext hk0
      have hrad := G.left_radius hK
      rw [hk_eq]
      linarith [hx.1]
    · have hkm1_lt : k.1 - 1 < k.1 := Nat.sub_lt hkpos Nat.zero_lt_one
      have hlower : (G.pts ⟨k.1 - 1, by omega⟩ + G.pts k) / 2 ≤ x := by
        have h := G.lower_midpoint_le_quantizeIdx hK x hkm1_lt
        have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (Nat.sub_add_cancel hkpos)
        rwa [hidx] at h
      have hkm1_sub : k.1 - 1 < K - 1 := by omega
      have hrad := G.mid_radius ⟨k.1 - 1, hkm1_sub⟩
      have h0 : (⟨k.1 - 1, Nat.lt_of_lt_of_le hkm1_sub (Nat.sub_le _ _)⟩ : Fin K) =
          ⟨k.1 - 1, by omega⟩ := Fin.ext rfl
      have h1 : (⟨(k.1 - 1) + 1, Nat.add_lt_of_lt_sub hkm1_sub⟩ : Fin K) = k :=
        Fin.ext (Nat.sub_add_cancel hkpos)
      rw [h0, h1] at hrad
      linarith

/-- Delay-vector quantization error bound: for $1 \le K$, $0 \le \delta$, and any
$t \in \mathbb{Z}$, $\|Y_t - \overline{Y}_t\|_2 \le \sqrt{L}\,\delta$. -/
theorem ValidGrid.norm_delayVec_sub_quantizeSeries_le {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hy : ∀ s : ℤ, y s ∈ Icc (-1 : ℝ) 1)
    (t : ℤ) :
    ‖delayVec L y t - delayVec L (G.quantizeSeries hK) t‖ ≤ Real.sqrt L * δ := by
  refine norm_delayVec_sub_le_of_coord_le hδ fun i ↦ ?_
  rw [abs_sub_comm]
  exact G.abs_quantize_sub_le hK (hy (t - i.1))

/-- Local constancy of `G.quantize`: for any $1 \le K$, if $x_0 \in \mathbb{R}$ is not equal to
any grid midpoint $(a_k^K + a_{k+1}^K) / 2$, then there exists $\varepsilon > 0$ such that
`G.quantize hK x = G.quantize hK x_0` whenever $|x - x_0| < \varepsilon$. -/
theorem ValidGrid.quantize_eq_of_not_midpoint {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {x₀ : ℝ}
    (hnot : ∀ k : Fin (K - 1),
      x₀ ≠ (G.pts ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩ +
        G.pts ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - x₀| < ε →
      G.quantize hK x = G.quantize hK x₀ := by
  by_cases hK2 : 2 ≤ K
  · let midPt : Fin (K - 1) → ℝ := fun k ↦
      (G.pts ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩ +
        G.pts ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) / 2
    let dists : Finset ℝ := Finset.univ.image fun k : Fin (K - 1) ↦ |midPt k - x₀|
    have hdists_ne : dists.Nonempty :=
      ⟨|midPt ⟨0, Nat.sub_pos_of_lt hK2⟩ - x₀|,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let ε : ℝ := dists.min' hdists_ne
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      exact abs_pos.mpr (sub_ne_zero.mpr (hnot k).symm)
    refine ⟨ε, hε_pos, fun x hx ↦ ?_⟩
    have hsame_sign : ∀ k : Fin (K - 1), (x < midPt k ↔ x₀ < midPt k) := by
      intro k
      have hm_mem : |midPt k - x₀| ∈ dists := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have hε_le : ε ≤ |midPt k - x₀| := Finset.min'_le dists _ hm_mem
      have hneq : x₀ ≠ midPt k := hnot k
      by_cases hlt : x₀ < midPt k
      · have hdist : |midPt k - x₀| = midPt k - x₀ := abs_of_pos (sub_pos.mpr hlt)
        have hx_lt : x < midPt k := by linarith [(abs_lt.mp hx).2]
        exact ⟨fun _ ↦ hlt, fun _ ↦ hx_lt⟩
      · have hgt : midPt k < x₀ := lt_of_le_of_ne (not_lt.mp hlt) hneq.symm
        have hdist : |midPt k - x₀| = x₀ - midPt k := by
          rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        have hm_lt_x : midPt k < x := by linarith [(abs_lt.mp hx).1]
        exact ⟨fun hlt' ↦ False.elim (lt_asymm hm_lt_x hlt'),
          fun hlt' ↦ False.elim (lt_asymm hgt hlt')⟩
    have hidx_eq : G.quantizeIdx hK x = G.quantizeIdx hK x₀ := by
      classical
      apply Fin.ext
      simp only [ValidGrid.quantizeIdx]
      refine Nat.find_congr' ?_
      intro j
      constructor
      · rintro ⟨hj, hcell⟩
        refine ⟨hj, fun hlt ↦ ?_⟩
        exact (hsame_sign ⟨j, Nat.lt_sub_of_add_lt hlt⟩).mp (hcell hlt)
      · rintro ⟨hj, hcell⟩
        refine ⟨hj, fun hlt ↦ ?_⟩
        exact (hsame_sign ⟨j, Nat.lt_sub_of_add_lt hlt⟩).mpr (hcell hlt)
    simp only [ValidGrid.quantize, hidx_eq]
  · have hKeq : K = 1 := by omega
    refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    have hidx : G.quantizeIdx hK x = G.quantizeIdx hK x₀ := Fin.ext (by omega)
    simp only [ValidGrid.quantize, hidx]

end Quantization

end Papers.arxiv_2409_19278
