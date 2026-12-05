module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.QuotientDualNorms

/-!
# Section 4 (Part 2c): Comparison Matrix and Dual Norm Formula

Formalizes the comparison matrix `zetaComparison`, its backward-substitution vector
`aVecComparison`, and Lemma `\label{l:comparison}` from Section 4 of Timur Oikhberg and Mary
Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`.

## Main declarations

- `zetaComparison`, `zetaComparison_def`, `aVecComparison`, `aVecComparison_def`
- `zetaComparison_eq_b_inv_of_isNTuple`, `zetaComparison_bounds`, `aVecComparison_mem_Icc`
- `lt_inv_b_of_not_exists_orbitClosure_isNTuple`, `aVec_zero_ne_aVecComparison_zero`
- `norm_quotientRowFunctional_comparison_le_one`, `quotient_norm_comparison_eq_sup`,
  `norm_linearComb_evalRenormed_comparison`, `norm_linearComb_evalRenormed_comparison_Icc`

## Source correspondence

- `\label{l:comparison}` (`arXiv:2405.11148v1`, Sec. 4, L1493–1652): all declarations in this
  module.

## Formalization Notes

- In `\label{l:comparison}` (`arXiv:2405.11148v1`, L1495), the statement assumes $s \in N$ rather
  than $s \in \widetilde{N}$ and excludes only tuples
  $(t_i^{\gamma_0}, \ldots, t_{i+n-1}^{\gamma_{n-1}}, t_{i+n}^\gamma)$ rather than all
  $t' \in N$ with $\iota(t') = (i, \ldots, i+n)$. Requiring $s \in \widetilde{N}$ and
  `¬ ∃ t', IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t'` repairs the lemma.
-/

public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty

section ComparisonLemma

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- Comparison matrix `𝓙(s)` identical to `zetaMatrixOfTuple b i t` except that the top-right
entry `(0, Fin.last n)` is replaced by `L ^ (-(c i n : ℤ))`. -/
@[expose] noncomputable def zetaComparison {X : Type*} (L : ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ) {n : ℕ} (i : ℕ)
    (t : Fin (n + 1) → X) (j k : Fin (n + 1)) : ℝ :=
  if (j, k) = (0, Fin.last n) then L ^ (-(c i n : ℤ)) else zetaMatrixOfTuple b i t j k

theorem zetaComparison_def {X : Type*} (L : ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    (c : ℕ → ℕ → ℕ) {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (j k : Fin (n + 1)) :
    zetaComparison L b c i t j k =
      if (j, k) = (0, Fin.last n) then L ^ (-(c i n : ℤ)) else zetaMatrixOfTuple b i t j k := rfl

/-- Backward-substitution vector `aVecComparison L lam b c i t` solving `𝓙(s) a = 1`. -/
@[expose] noncomputable def aVecComparison {X : Type*} (L : ℝ) (lam : ℕ → ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ) {n : ℕ} (i : ℕ)
    (t : Fin (n + 1) → X) : Fin (n + 1) → ℝ :=
  upperTriDiagSolution (fun k : Fin (n + 1) ↦ lam (i + k.1)) (zetaComparison L b c i t)

theorem aVecComparison_def {X : Type*} (L : ℝ) (lam : ℕ → ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ) {n : ℕ} (i : ℕ)
    (t : Fin (n + 1) → X) : aVecComparison L lam b c i t =
      upperTriDiagSolution (fun k : Fin (n + 1) ↦ lam (i + k.1)) (zetaComparison L b c i t) := rfl

section ComparisonComb

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}

/-- When `s : IsNTuple G' t₀ i n s` is almost equivalent to `t`, every entry `(j, k) ≠ (0, last n)`
of `zetaComparison` equals `(b (i + j.1) (tupleSlice s j.1 k.1 ...))⁻¹`. -/
theorem zetaComparison_eq_b_inv_of_isNTuple (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {t s : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (hs : IsNTuple G' t₀ i n s)
    (halm : IsAlmostEquiv G t s) {j k : Fin (n + 1)} (hjk : j < k)
    (hne : (j, k) ≠ (0, Fin.last n)) :
    zetaComparison L b c i t j k = (b (i + j.1) (tupleSlice s j.1 k.1 hjk.le (Fin.is_le k)))⁻¹ := by
  simp only [zetaComparison, hne, ↓reduceIte, zetaMatrixOfTuple_of_lt b i t hjk]
  exact congrArg Inv.inv ((hcomb.b_eq_iff_orbitClosure (ht.slice hjk (Fin.is_le k))
    (hs.slice hjk (Fin.is_le k))).mpr (halm.orbitClosure_tupleSlice_eq hjk hne))

/-- Superdiagonal decay bound `0 ≤ zetaComparison L b c i t j k ≤ 9 ^ (4 - 3 * (k + 1))`. -/
theorem zetaComparison_bounds (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {j k : Fin (n + 1)} (hjk : j < k) :
    0 ≤ zetaComparison L b c i t j k ∧
      zetaComparison L b c i t j k ≤ (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)) := by
  by_cases htop : (j, k) = (0, Fin.last n)
  · simp only [zetaComparison, htop, ↓reduceIte]
    refine ⟨zpow_nonneg hcomb.pos_L.le _, ?_⟩
    have hkc : k = Fin.last n := (Prod.mk.inj htop).2
    have hexp_c : 3 * ((i + n : ℕ) : ℤ) - 1 ≤ (c i n : ℤ) :=
      (zpow_le_zpow_iff_right₀ hcomb.one_lt_L).mp ((hcomb.pow_le_b ht).trans (hcomb.b_mem_Icc ht).2)
    have hn1 : 1 ≤ n := ht.1
    have hexp_nn : 0 ≤ (3 * ((k : ℤ) + 1) - 4 : ℤ) := by rw [hkc]; simp; omega
    have h9_le : (9 : ℝ) ^ (3 * ((k : ℤ) + 1) - 4) ≤ L ^ (c i n : ℤ) := by
      have h1 : (9 : ℝ) ^ (3 * ((k : ℤ) + 1) - 4) ≤ L ^ (3 * ((k : ℤ) + 1) - 4) := by
        lift (3 * ((k : ℤ) + 1) - 4) to ℕ using hexp_nn with m hm
        rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ (by norm_num) hcomb.nine_lt_L.le m
      exact h1.trans (zpow_le_zpow_right₀ hcomb.one_le_L (by rw [hkc]; simp; omega))
    rw [zpow_neg]
    calc (L ^ (c i n : ℤ))⁻¹ ≤ ((9 : ℝ) ^ (3 * ((k : ℤ) + 1) - 4))⁻¹ :=
          inv_anti₀ (zpow_pos (by norm_num) _) h9_le
      _ = (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)) := by rw [← zpow_neg]; congr 1; ring
  · simpa [zetaComparison, htop] using zetaMatrixOfTuple_bounds hcomb ht hjk

/-- Every coordinate of `aVecComparison L lam b c i t` lies in `[4 / 5, 1]`. -/
theorem aVecComparison_mem_Icc (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (k : Fin (n + 1)) :
    (4 / 5 : ℝ) ≤ aVecComparison L lam b c i t k ∧ aVecComparison L lam b c i t k ≤ 1 :=
  upperTriDiagSolution_mem_Icc (fun m ↦ hlam_bounds (i + m.1))
    (fun _ _ hjk ↦ zetaComparison_bounds hcomb ht hjk) k

/-- If `s : IsNTildeTuple G t₀ i n s` has `[s] ≠ [t']` for all `t' : IsNTuple G' t₀ i n t'`, then
`IsNTuple G' t₀ i n` has infinitely many `orbitClosure G` classes and hence
`L ^ (-(c i n : ℤ)) < (b i t)⁻¹`. -/
theorem lt_inv_b_of_not_exists_orbitClosure_isNTuple
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t)
    {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t') :
    L ^ (-(c i n : ℤ)) < (b i t)⁻¹ := by
  have hinf : (orbitClosure G '' {t' : Fin (n + 1) → X | IsNTuple G' t₀ i n t'}).Infinite := by
    intro hfin; obtain ⟨sSeq, hsSeq, htend⟩ := hs.exists_tendsto_isNTuple hG'
    have : Finite (orbitClosure G '' {t' : Fin (n + 1) → X | IsNTuple G' t₀ i n t'}) :=
      hfin.to_subtype
    obtain ⟨C_oc, hC_inf⟩ := Finite.exists_infinite_fiber fun m ↦
      (⟨orbitClosure G (sSeq m), sSeq m, hsSeq m, rfl⟩ :
        orbitClosure G '' {t' : Fin (n + 1) → X | IsNTuple G' t₀ i n t'})
    obtain ⟨t', ht', ht'_eq⟩ := C_oc.2
    have hfreq : ∃ᶠ m in atTop, sSeq m ∈ orbitClosure G t' := by
      rw [Filter.frequently_atTop]; intro M
      obtain ⟨m, hm_fib, hm_gt⟩ := (Set.infinite_coe_iff.mp hC_inf).exists_gt M
      exact ⟨m, hm_gt.le, (by simpa [ht'_eq] using congrArg Subtype.val hm_fib :
        orbitClosure G (sSeq m) = orbitClosure G t') ▸ self_mem_orbitClosure G (sSeq m)⟩
    exact hno ⟨t', ht', (mem_orbitClosure_iff_orbitClosure_eq hG).mp
      ((isClosed_orbitClosure G t').mem_of_frequently_of_tendsto hfreq htend)⟩
  have hb_lt := hcomb.b_lt_pow_of_infinite ht.1 hinf ht
  rw [← zpow_natCast] at hb_lt; rw [zpow_neg]
  exact (inv_lt_inv₀ (zpow_pos hcomb.pos_L _) (hcomb.b_pos ht)).mpr hb_lt

/-- When `L ^ (-(c i n : ℤ)) < (b i t)⁻¹`, coordinate `0` of `aVec` and `aVecComparison` differ. -/
theorem aVec_zero_ne_aVecComparison_zero (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_ne : ∀ j : ℕ, lam j ≠ 0) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t') :
    aVec lam b i t 0 ≠ aVecComparison L lam b c i t 0 := by
  have hn1 : 1 ≤ n := ht.1
  have hlt := lt_inv_b_of_not_exists_orbitClosure_isNTuple hcomb hG' hG ht hs hno
  have hlastIdx : (⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by simp)
  have hlast_eq : zetaMatrixOfTuple b i t 0 ⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      (b i t)⁻¹ := hlastIdx ▸ zetaMatrixOfTuple_zero_last b hn1 i t
  have hcomp_eq : zetaComparison L b c i t 0 ⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      L ^ (-(c i n : ℤ)) := by rw [hlastIdx]; simp [zetaComparison]
  refine upperTriDiagSolution_diff_zero_of_diff_last (by omega) (fun m ↦ hlam_ne (i + m.1)) rfl
    (fun j k hne ↦ by
      have hne' : (j, k) ≠ (0, Fin.last n) := fun h ↦ hne (by simpa [Fin.last] using h)
      simp [zetaComparison, hne'])
    (by rw [hlast_eq, hcomp_eq]; exact hlt.ne')

private lemma norm_quotientRowFunctional_comparison_zero_le_one
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G)) {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s) :
    ‖quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1))
      (zetaComparison L b c i t) 0‖ ≤ 1 := by
  let N := tripleNorm hcomb hlam_nn; have hn1 : 1 ≤ n := ht.1
  refine opNorm_le_one_of_forall_mk N hN s _ fun y ↦ ?_; rw [quotientRowFunctional_mk]
  refine (abs_add_sum_mul_le _ (hlam_nn _)
    (fun j hj ↦ (zetaComparison_bounds hcomb ht (Finset.mem_filter.mp hj).2).1) _ _).trans ?_
  have hcont_t : Continuous fun g : G ↦
      tupleAct (g : LatticeIsometry C₀(X, ℝ))
        (tupleSlice t 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) :=
    continuous_pi fun r ↦ (continuous_latticeHomeomorph_eval _).comp continuous_subtype_val
  have hg_ex : ∀ m : ℕ, ∃ g : G',
      dist (tupleAct (g : LatticeIsometry C₀(X, ℝ))
          (tupleSlice t 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)))
        (tupleSlice s 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨_, ⟨g, rfl⟩, hball⟩ := Metric.mem_closure_iff.mp
      (halm.2.1.symm ▸ self_mem_orbitClosure G _) (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨g', hg'_b, hg'⟩ := hG'.inter_open_nonempty _ (Metric.isOpen_ball.preimage hcont_t)
      ⟨g, by simpa [Metric.mem_ball, dist_comm] using hball⟩
    exact ⟨⟨g', hg'⟩, by simpa [Metric.mem_ball] using hg'_b⟩
  have hx_ex : ∀ m : ℕ, ∃ x ∈ gPrimeOrbit G' (t₀ (i + n)),
      dist x (s (Fin.last n)) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp
      ((closure_gPrimeOrbit_eq hG' _).symm ▸ hs.2 (Fin.last n)) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, by simpa [dist_comm] using hdist⟩
  let w : ℕ → Fin (n + 1) → X := fun m r ↦
    if hr : r.1 < n then ((hg_ex m).choose : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph (t r)
    else (hx_ex m).choose
  have hw_nt : ∀ m, IsNTuple G' t₀ i n (w m) := fun m ↦ ⟨ht.1, fun r ↦ by
    dsimp only [w]; split_ifs with hr
    · exact latticeHomeomorph_mem_gPrimeOrbit (ht.2 r) (hg_ex m).choose
    · simpa [show r.1 = n by omega] using (hx_ex m).choose_spec.1⟩
  have hw_tend : ∀ r : Fin (n + 1), Tendsto (fun m ↦ w m r) atTop (𝓝 (s r)) := fun r ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm ↦ ?_⟩; have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by gcongr
    dsimp only [w]; split_ifs with hr
    · simpa [tupleAct_apply, tupleSlice_apply] using ((dist_pi_lt_iff (by positivity)).mp
        (hg_ex m).choose_spec ⟨r.1, by omega⟩).trans_le (hdiv.trans hM.le)
    · rw [show r = Fin.last n from Fin.ext (by simp; omega)]
      exact (hx_ex m).choose_spec.2.trans_le (hdiv.trans hM.le)
  have hbound : ∀ m : ℕ, lam (i + (0 : Fin (n + 1)).1) * |y.val (w m 0)| +
      ∑ j ∈ Finset.univ.filter ((0 : Fin (n + 1)) < ·),
        zetaComparison L b c i t 0 j * |y.val (w m j)| ≤ ‖y‖ := fun m ↦ by
    have hsum_succ : ∑ j ∈ Finset.univ.filter ((0 : Fin (n + 1)) < ·),
          zetaComparison L b c i t 0 j * |y.val (w m j)| =
        ∑ r : Fin n, zetaComparison L b c i t 0 r.succ * |y.val (w m r.succ)| := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_pos]
    have hterm : ∀ r : Fin n, zetaComparison L b c i t 0 r.succ * |y.val (w m r.succ)| ≤
        |y.val (w m r.succ)| /
          b i (tupleSlice (w m) 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) := fun r ↦ by
      by_cases hr_last : r.succ = Fin.last n
      · have hb_eq : b i (tupleSlice (w m) 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) =
            b i (w m) := b_cast_eq b (by simp [hr_last]) i _ _ fun q ↦ by
          simp only [tupleSlice_apply]; congr 1; ext; simp
        simp only [zetaComparison, hr_last, ↓reduceIte]
        rw [hb_eq, div_eq_mul_inv, mul_comm, zpow_neg, zpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (hcomb.b_pos (hw_nt m)) (hcomb.b_le_pow (hw_nt m))) (abs_nonneg _)
      · have hrl : r.succ.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.succ.isLt) fun h ↦
          hr_last (Fin.ext (by simpa [Fin.val_last] using h))
        have hne : ((0 : Fin (n + 1)), r.succ) ≠ (0, Fin.last n) :=
          fun h ↦ hr_last (Prod.mk.inj h).2
        have hslice_w : tupleSlice (w m) 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ) =
            tupleAct ((hg_ex m).choose : LatticeIsometry C₀(X, ℝ))
              (tupleSlice t 0 r.succ.1 (Fin.succ_pos r).le (Fin.is_le r.succ)) := by
          ext q; have hqn : q.1 < n := by have := q.isLt; omega
          simp only [tupleSlice_apply, tupleAct_apply, w, hqn, ↓reduceDIte, Nat.zero_add]
          congr 2; ext; simp
        have hb_w : b i (tupleSlice (w m) 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) =
            b i (tupleSlice t 0 r.succ.1 (Fin.succ_pos r).le (Fin.is_le r.succ)) :=
          hslice_w ▸ hcomb.b_tupleAct_gPrime (ht.slice (Fin.succ_pos r) (Fin.is_le r.succ)) _
        simp only [zetaComparison, hne, ↓reduceIte, zetaMatrixOfTuple_of_lt b i t (Fin.succ_pos r),
          Fin.val_zero, Nat.add_zero]
        rw [hb_w, div_eq_mul_inv, mul_comm]
    rw [RenormedLattice.norm_eq, hsum_succ, Fin.val_zero, Nat.add_zero]
    exact (add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ hterm r)).trans
      ((rhoTupleFun_def lam b i (w m) y.val).symm ▸
        rhoTupleFun_le_tripleNorm hcomb hlam_nn (hw_nt m) y.val)
  exact le_of_tendsto ((tendsto_const_nhds.mul ((map_continuous y.val).continuousAt.tendsto.comp
    (hw_tend 0)).abs).add (tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul
    ((map_continuous y.val).continuousAt.tendsto.comp (hw_tend j)).abs))
    (Filter.Eventually.of_forall hbound)

private lemma norm_quotientRowFunctional_comparison_pos_le_one
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s) {k : Fin (n + 1)}
    (hk_pos : 0 < k.1) :
    ‖quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1))
      (zetaComparison L b c i t) k‖ ≤ 1 := by
  let N := tripleNorm hcomb hlam_nn
  have hne0 : (0 : Fin (n + 1)) ≠ k := Fin.ne_of_val_ne hk_pos.ne'.symm
  let β : Fin (n + 1) → ℝ := fun j ↦
    if j = k then lam (i + k.1) else if k < j then zetaMatrixOfTuple b i t k j else 0
  have hsplit_β : ∀ (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)), β j * v j =
      (if j = k then lam (i + k.1) * v k else 0) +
        (if k < j then zetaMatrixOfTuple b i t k j * v j else 0) := fun v j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [β]
    · by_cases hlt : k < j <;> simp [β, hjk, hlt]
  have hrow_eq : ∀ {u : Fin (n + 1) → X} (hu : Function.Injective u)
      (ζ : Fin (n + 1) → Fin (n + 1) → ℝ) (hζ : ∀ j, ζ k j = zetaMatrixOfTuple b i t k j),
      ‖quotientRowFunctional N hN u (fun m ↦ lam (i + m.1)) ζ k‖ =
        ‖∑ j : Fin (n + 1), β j • evalRenormed N hN (u j)‖ := fun hu ζ hζ ↦ by
    refine dual_norm_quotient_eq_evalRenormed N hN hu β _ fun v ↦ ?_
    rw [quotientRowFunctional_symm_apply]
    simp only [hsplit_β v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_filter]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hζ j]
  have hslice_sum : ∀ u : Fin (n + 1) → X, (∑ j : Fin (n + 1), β j • evalRenormed N hN (u j)) =
      ∑ r : Fin (n - 1 + 1),
        β ⟨1 + r.1, by omega⟩ • evalRenormed N hN (tupleSlice u 1 n halm.1 le_rfl r) := fun u ↦ by
    rw [Fin.sum_univ_succ, show β 0 = 0 by simp [β, hne0], zero_smul, zero_add]
    refine Finset.sum_bij' (fun r _ ↦ ⟨r.1, by omega⟩) (fun r _ ↦ ⟨r.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Fin.ext rfl)
      (fun _ _ ↦ Fin.ext rfl) fun r _ ↦ ?_
    simp only [tupleSlice_apply, show r.succ = ⟨1 + r.1, by omega⟩ from Fin.ext (by simp; omega)]
  rw [hrow_eq (hs.injective hdisj) (zetaComparison L b c i t) (fun j ↦ by
      simp only [zetaComparison_def,
        show (k, j) ≠ (0, Fin.last n) from fun h ↦ hne0 (Prod.mk.inj h).1.symm, ↓reduceIte]),
    hslice_sum s, norm_linearComb_evalRenormed_eq_of_orbitClosure hcomb hlam_nn hG' halm.2.2.symm,
    ← hslice_sum t, ← hrow_eq (ht.injective hdisj) (zetaMatrixOfTuple b i t) (fun _ ↦ rfl)]
  exact norm_zStarRow_le_one hcomb hlam_nn hG' ht k

/-- Every row functional of `zetaComparison L b c i t` on `TupleQuotient _ _ s` has dual norm `≤ 1`
when `IsAlmostEquiv G t s`. -/
theorem norm_quotientRowFunctional_comparison_le_one
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s) (k : Fin (n + 1)) :
    ‖quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1))
      (zetaComparison L b c i t) k‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have hk : k = 0 := Fin.ext hk0; subst hk
    exact norm_quotientRowFunctional_comparison_zero_le_one hcomb hlam_nn hG' ht hs halm
  · exact norm_quotientRowFunctional_comparison_pos_le_one hcomb hlam_nn hG' hdisj ht hs halm hk_pos

/-- Supremum formula for the quotient norm on `TupleQuotient _ _ s` in terms of the row functionals
of `zetaComparison L b c i t`. -/
theorem quotient_norm_comparison_eq_sup (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t')
    {u : Fin (n + 1) → ℝ} (hu : ∀ k, 4 / 5 ≤ u k ∧ u k ≤ 1) :
    let e := tupleQuotientEquivPi (tripleNorm hcomb hlam_nn) hN (hs.injective hdisj)
    ‖e.symm u‖ = ⨆ k : Fin (n + 1),
      quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1))
        (zetaComparison L b c i t) k (e.symm u) := by
  have hζ_last : zetaComparison L b c i t 0 (Fin.last n) = L ^ (-(c i n : ℤ)) := by
    simp [zetaComparison]
  refine quotient_norm_eq_sup_of_sep hcomb hlam_nn hlam_anti hlam_tend hdisj ht hs
    (zetaComparison L b c i t) (hζ_last ▸ zpow_pos hcomb.pos_L _)
    (fun hjk hne ↦ by simp [zetaComparison, hne, zetaMatrixOfTuple_of_lt b i t hjk])
    (norm_quotientRowFunctional_comparison_le_one hcomb hlam_nn hG' hdisj ht hs halm)
    (fun ε hε ↦ ?_) hu
  obtain ⟨U, hU_open, hs_U, hU_disj, hU_avoid⟩ :=
    exists_disjoint_nbhd_avoiding_pqeExceptional hcomb hG hdisj ht hs halm hno hε
  refine ⟨U, hU_open, hs_U, hU_disj, fun p q hip hp hq hpq t' ht' hcond ↦ hU_avoid p q hip hp hq hpq
    t' ((isPQEExceptional_iff _ _ _ _ _ _ _ _ hip hp hq hpq _).mpr ⟨ht', ?_⟩)⟩
  split_ifs at hcond ⊢ with hpin
  · rw [← show (zetaComparison L b c i t 0 (Fin.last n))⁻¹ / (1 + ε) =
      (1 + ε)⁻¹ * L ^ (c i n : ℕ) by rw [hζ_last, zpow_neg, inv_inv, zpow_natCast, div_eq_inv_mul]]
    exact hcond
  · exact hcond

/-- Dual comparison identity: for `t : IsNTuple G' t₀ i n t`, `s : IsNTildeTuple G t₀ i n s` with
`IsAlmostEquiv G t s` and no `t' : IsNTuple G' t₀ i n t'` satisfying `[s] = [t']`, and weights `β`
with `|1 - β k| ≤ 1 / 5`,
`‖∑ k, β k • evalRenormed _ _ (s k)‖ = ∑ k, β k * aVecComparison L lam b c i t k`. -/
theorem norm_linearComb_evalRenormed_comparison (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t')
    {β : Fin (n + 1) → ℝ} (hβ : ∀ k, |1 - β k| ≤ 1 / 5) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ =
      ∑ k : Fin (n + 1), β k * aVecComparison L lam b c i t k :=
  norm_linearComb_of_sup_zeta (tripleNorm hcomb hlam_nn) hN hlam_bounds (hs.injective hdisj)
    (zetaComparison L b c i t) (fun _ _ hjk ↦ zetaComparison_bounds hcomb ht hjk)
    (norm_quotientRowFunctional_comparison_le_one hcomb hlam_nn hG' hdisj ht hs halm)
    (quotient_norm_comparison_eq_sup hcomb hlam_nn hlam_anti hlam_tend hG' hG hdisj ht hs halm hno
      (aVecComparison_mem_Icc hcomb hlam_bounds ht)) hβ

/-- Version of `norm_linearComb_evalRenormed_comparison` for weights `β k ∈ [4 / 5, 1]`. -/
theorem norm_linearComb_evalRenormed_comparison_Icc (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (halm : IsAlmostEquiv G t s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t')
    {β : Fin (n + 1) → ℝ} (hβ : ∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ =
      ∑ k : Fin (n + 1), β k * aVecComparison L lam b c i t k :=
  norm_linearComb_evalRenormed_comparison hcomb hlam_nn hlam_anti hlam_tend hlam_bounds hG' hG
    hdisj ht hs halm hno fun k ↦ abs_le.mpr ⟨by linarith [(hβ k).2], by linarith [(hβ k).1]⟩

end ComparisonComb

end ComparisonLemma

end Papers.arxiv_2405_11148

end
