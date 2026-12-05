module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Homogeneous
   Polynomials and the Generalized $q$-Exponential Operator", arXiv:2409.06878,
   https://arxiv.org/abs/2409.06878, DOI: https://doi.org/10.46298/cm.16723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06878.QDifferentialOps
public import Papers.arxiv_2409_06878.DeformedPoly

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 5: The Deformed $q$-Exponential Operator

Formalization of Section 5 (`cimart.tex:624-798`) of Ronald Orozco
López (`arXiv:2409.06878`): operator specializations, `prop_translation`, `theo_opeE_exp`,
`eqn_ope_EI`, `eqn_ope_EII` (disproof + sign repair), diagonalization (`tsum_diag_eq_tsum_prod`,
`tsum_diag_eq_tsum_tsum`, `summable_diag_of_summable_prod`, `hasSum_diag_of_summable_prod`),
`theo_opeE_prod_exp`, `coro1`--`coro4` (disproof + repair of `coro3`), and `theo_oper_ax/bx`.

## Source correspondence

* `cimart.tex:632-650`: `chenOp_eq_deformedQExpOp`, `saadOp_eq_deformedQExpOp`,
  `extonOp_eq_deformedQExpOp`, `extonOp_eq_tsum_phi11_coeff`, `rogersRamanujanOp_eq_deformedQExpOp`.
* `cimart.tex:652-688`: `deformedQExpOp_pow`, `deformedQExpOp_pow_of_norm_lt_one`,
  `deformedQExpOp_deformedQExp`, `summable_deformedQExpOp_deformedQExp`,
  `deformedQExpOp_inv_qPochhammerInf`.
* `cimart.tex:689-698`: `deformedQExpOp_qPochhammerInf_cimart_false`,
  `deformedQExpOp_qPochhammerInf`, `deformedQExpOp_qPochhammerInf_of_norm_lt_one`.
* `cimart.tex:700-715`: `summable_deformedQExpOp_mul_deformedQExp`,
  `hasSum_deformedQExpOp_mul_deformedQExp`, `deformedQExpOp_mul_deformedQExp`.
* `cimart.tex:717-745`: `deformedQExpOp_inv_qPochhammerInf_mul`,
  `deformedQExpOp_qPochhammerInf_div`, `deformedQExpOp_qPochhammerInf_div_cimart_false`,
  `deformedQExpOp_qPochhammerInf_div'`.
* `cimart.tex:747-798`: `deformedQExpOp_qPochhammerInf_div_eq_deformedPhi21`,
  `deformedQExpOp_qPochhammerInf_mul`.

## Formalization Notes

* `cimart.tex:653` (`prop_translation`): writes $u, v$ for $u, y$ and omits $(q; q)_k \ne 0$.
* `cimart.tex:689-698` (`eqn_ope_EII`): writes $+a y$ instead of $-(a y)$
  (`deformedQExpOp_qPochhammerInf_cimart_false`, `deformedQExpOp_qPochhammerInf`).
* `cimart.tex:739-745` (`coro3`): omits $(b x; q)_k$ in the numerator
  (`deformedQExpOp_qPochhammerInf_div_cimart_false`, `deformedQExpOp_qPochhammerInf_div'`).
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma deformedQExpOp_congr_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q u y x : 𝕜}
    (hq : ‖q‖ ≤ 1) {r : ℝ} (hr : 0 < r) (hx : ‖x‖ < r) {f g : 𝕜 → 𝕜}
    (hfg : ∀ t : 𝕜, ‖t‖ < r → f t = g t) :
    deformedQExpOp q u y f x = deformedQExpOp q u y g x := by
  rw [deformedQExpOp_eq_tsum, deformedQExpOp_eq_tsum]
  exact tsum_congr fun k ↦ by rw [iterate_chenLiuDeriv_congr_ball hq hr hfg k x hx]

private lemma inv_qPochhammerInf_eq_deformedQExp_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q a x : 𝕜} (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ‖x‖ < r ∧ (∀ t : 𝕜, ‖t‖ < r → ‖a * t‖ < 1) ∧
      (∀ t : 𝕜, ‖t‖ < r →
        (TauCeti.qPochhammerInf (a * t) q)⁻¹ = QCalculus.deformedQExp q 1 (a * t)) := by
  obtain ⟨r, hr, hxr, hdom⟩ :=
    deformedQExp_radius_pos_and_bound (u := (1 : 𝕜)) (Or.inr ⟨norm_one.le, hax⟩)
  have hbt : ∀ t : 𝕜, ‖t‖ < r → ‖a * t‖ < 1 := fun t ht ↦ by
    rcases hdom t ht with h | ⟨_, h⟩ <;> [norm_num at h; exact h]
  exact ⟨r, hr, hxr, hbt, fun t ht ↦ (QCalculus.deformedQExp_one_mid hq (hbt t ht)).symm⟩

private lemma norm_pow_mul_lt_one {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜} (hq : ‖q‖ < 1)
    (hc : ‖c‖ < 1) (k : ℕ) : ‖c * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc

private lemma qPochhammerInf_split_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q = TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma inv_qPochhammerInf_split_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (k : ℕ) :
    (TauCeti.qPochhammerInf (c * q ^ k) q)⁻¹ =
      TauCeti.qPochhammer c q k / TauCeti.qPochhammerInf c q := by
  refine eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc) ?_
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k, mul_comm, mul_inv_cancel_right₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_mul_lt_one hq hc k))]

private lemma qBinom_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k m : ℕ} (hkm : k ≤ m) :
    QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m =
      (TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹ := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm, div_div,
    mul_comm (TauCeti.qPochhammer q q k * _), ← div_div,
    div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m), one_div, mul_inv]

private lemma deformedPhi11_zero_term {𝕜 : Type*} [NormedField 𝕜] (c q u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![0] ![c] q u z n =
      (u * q) ^ (n.choose 2) * (TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n)⁻¹ *
        ((-1 : 𝕜) ^ n * z ^ n) := by
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  rw [mul_pow u q, div_eq_mul_inv]; ring

private lemma deformedPhi21_zero_term {𝕜 : Type*} [NormedField 𝕜] (a c q u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![a, 0] ![c] q u z n =
      u ^ (n.choose 2) * (TauCeti.qPochhammer a q n /
        (TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n)) * z ^ n := by
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
    mul_one, show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, div_eq_mul_inv]
  ring

private lemma norm_deformedQExp_pow_mul_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q v a x : 𝕜} (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1)) (c : 𝕜)
    (hc : ‖c‖ ≤ 1) : ‖QCalculus.deformedQExp q v (a * c * x)‖ ≤
      ∑' m : ℕ, ‖QCalculus.deformedQExpTerm q v (a * x) m‖ := by
  have hacx : ‖a * c * x‖ ≤ ‖a * x‖ := by
    rw [show a * c * x = c * (a * x) by ring, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hs1 := QCalculus.summable_norm_deformedQExpTerm hq
    (hvax.imp id fun ⟨hv, hax⟩ ↦ ⟨hv, hacx.trans_lt hax⟩)
  rw [QCalculus.deformedQExp_eq_tsum]
  refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun m ↦ ?_)
    (QCalculus.summable_norm_deformedQExpTerm hq hvax))
  rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, norm_mul, norm_mul, norm_div,
    norm_div]
  gcongr; rw [norm_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hacx m

private lemma qPochhammer_half_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) :
    TauCeti.qPochhammer c (1 / 2) m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have h0 := (TauCeti.qPochhammer_pos (q := (1 / 2 : ℝ)) hc1 (by norm_num) (by norm_num) m).le
    exact (mul_le_of_le_one_right h0 (sub_le_self _ (by positivity))).trans ih

private lemma qPochhammerInf_half_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    TauCeti.qPochhammerInf c (1 / 2) ≤ 1 :=
  le_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num) c)
    (Filter.Eventually.of_forall (qPochhammer_half_le_one hc0 hc1))

private lemma qPochhammerInf_half_pos {c : ℝ} (hc : c < 1) (hc' : ‖c‖ < 1) :
    0 < TauCeti.qPochhammerInf c (1 / 2) :=
  lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num) c)
    (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos (q := (1 / 2 : ℝ))
      hc (by norm_num) (by norm_num) m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) hc').symm

end PrivateHelpers

section Diagonalization

private def antidiagonalSigmaEquiv : (m : ℕ) × Fin (m + 1) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨k, hk⟩⟩
    have hm : k + (m - k) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hm ((Fin.heq_ext_iff (congrArg (· + 1) hm)).mpr rfl)
  right_inv q := by rcases q with ⟨k, n⟩; exact Prod.ext rfl (Nat.add_sub_cancel_left k n)

/-- Diagonal reindexing for summable families on `ℕ × ℕ`. -/
theorem tsum_diag_eq_tsum_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T3Space E] {F : ℕ → ℕ → E} (hF : Summable (Function.uncurry F)) :
    (∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), F k (m - k)) = ∑' p : ℕ × ℕ, F p.1 p.2 := by
  have htsum : (∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), F k (m - k)) =
      ∑' m : ℕ, ∑' c : Fin (m + 1), (Function.uncurry F ∘ antidiagonalSigmaEquiv) ⟨m, c⟩ :=
    tsum_congr fun m ↦ by
      dsimp only [Function.comp_apply, antidiagonalSigmaEquiv, Equiv.coe_fn_mk,
        Function.uncurry_def]
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ F k (m - k)) (m + 1)]
  rw [htsum, ← (antidiagonalSigmaEquiv.summable_iff.mpr hF).tsum_sigma' fun _ ↦
    (hasSum_fintype _).summable]
  exact antidiagonalSigmaEquiv.tsum_eq (Function.uncurry F)

/-- Diagonal reindexing to an iterated sum over complete normed additive groups. -/
theorem tsum_diag_eq_tsum_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → ℕ → E} (hF : Summable (Function.uncurry F)) :
    (∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), F k (m - k)) = ∑' k : ℕ, ∑' n : ℕ, F k n :=
  (tsum_diag_eq_tsum_prod hF).trans hF.tsum_prod

/-- Summability of antidiagonal partial sums when `Function.uncurry F` is summable on `ℕ × ℕ`. -/
theorem summable_diag_of_summable_prod {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → ℕ → E} (hF : Summable (Function.uncurry F)) :
    Summable fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), F k (m - k) := by
  refine (antidiagonalSigmaEquiv.summable_iff.mpr hF).sigma.congr fun m ↦ ?_
  dsimp only [Function.comp_apply, antidiagonalSigmaEquiv, Equiv.coe_fn_mk, Function.uncurry_def]
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ F k (m - k)) (m + 1)]

/-- `HasSum` for antidiagonal partial sums with limit `∑' k, ∑' n, F k n`. -/
theorem hasSum_diag_of_summable_prod {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → ℕ → E} (hF : Summable (Function.uncurry F)) :
    HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), F k (m - k))
      (∑' k : ℕ, ∑' n : ℕ, F k n) :=
  (tsum_diag_eq_tsum_tsum hF) ▸ (summable_diag_of_summable_prod hF).hasSum

end Diagonalization

section OperatorSpecializations

/-- Chen's operator (`cimart.tex:634`): $\mathrm{T}(b D_q) = \mathrm{E}(b D_q \mid 1)$. -/
theorem chenOp_eq_deformedQExpOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q b : 𝕜)
    (f : 𝕜 → 𝕜) (x : 𝕜) : chenOp q b f x = deformedQExpOp q 1 b f x := chenOp_def q b f x

/-- Saad's operator (`cimart.tex:638`): $\mathrm{R}(b D_q) = \mathrm{E}(-b D_q \mid q)$. -/
theorem saadOp_eq_deformedQExpOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q b : 𝕜)
    (f : 𝕜 → 𝕜) (x : 𝕜) : saadOp q b f x = deformedQExpOp q q (-b) f x := saadOp_def q b f x

/-- Rogers--Ramanujan operator (`cimart.tex:649`). -/
theorem rogersRamanujanOp_eq_deformedQExpOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q y : 𝕜)
    (f : 𝕜 → 𝕜) (x : 𝕜) : rogersRamanujanOp q y f x = deformedQExpOp q (q ^ 2) (q * y) f x :=
  rogersRamanujanOp_def q y f x

/-- Exton's operator (`cimart.tex:642`): $\mathcal{E}(y D_q) = \mathrm{E}(y D_q \mid \sqrt{q})$. -/
theorem extonOp_eq_deformedQExpOp (q y : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    extonOp q y f x = deformedQExpOp q (q ^ (1 / 2 : ℂ)) y f x := extonOp_def q y f x

/-- Termwise ${}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -y D_q)$ form of Exton's operator
(`cimart.tex:642-645`). -/
theorem extonOp_eq_tsum_phi11_coeff (q y : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    extonOp q y f x = ∑' n : ℕ,
      QCalculus.basicHypergeomTerm ![0] ![-(q ^ (1 / 2 : ℂ))] (q ^ (1 / 2 : ℂ)) (-y) n *
        (QCalculus.chenLiuDeriv q)^[n] f x := by
  rw [extonOp_def, deformedQExpOp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  have hden : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) n *
      TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n = TauCeti.qPochhammer q q n := by
    rw [← QCalculus.qPochhammer_sq_sq, ← Complex.cpow_nat_mul]; norm_num
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  rw [hden, neg_pow y n]
  calc (q ^ (1 / 2 : ℂ)) ^ n.choose 2 * (y ^ n / TauCeti.qPochhammer q q n) *
        (QCalculus.chenLiuDeriv q)^[n] f x
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((q ^ (1 / 2 : ℂ)) ^ n.choose 2 *
        (y ^ n / TauCeti.qPochhammer q q n) * (QCalculus.chenLiuDeriv q)^[n] f x) := by
        rw [h1, one_mul]
    _ = _ := by ring

end OperatorSpecializations

section MonomialAndExponentialAction

/-- Polynomial translation formula (`cimart.tex:652-667`, `prop_translation`) under
$\forall k \le n,\ (q; q)_k \ne 0$. -/
theorem deformedQExpOp_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜} (u y x : 𝕜) (n : ℕ)
    (hqq : ∀ k ≤ n, TauCeti.qPochhammer q q k ≠ 0) :
    deformedQExpOp q u y (fun t ↦ t ^ n) x = deformedHomogPoly x y u q n := by
  rw [deformedQExpOp_eq_tsum, tsum_eq_sum (s := Finset.range (n + 1)), deformedHomogPoly_def]
  · refine Finset.sum_congr rfl fun k hk ↦ by
      rw [QCalculus.iterate_chenLiuDeriv_pow]
      field_simp [hqq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    simp [QCalculus.iterate_chenLiuDeriv_pow, QAnalogue.qBinom_eq_zero_of_lt q hk]

/-- Polynomial translation formula (`cimart.tex:652-667`, `prop_translation`) for
$\lVert q \rVert < 1$. -/
theorem deformedQExpOp_pow_of_norm_lt_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (u y x : 𝕜) (n : ℕ) :
    deformedQExpOp q u y (fun t ↦ t ^ n) x = deformedHomogPoly x y u q n :=
  deformedQExpOp_pow u y x n fun k _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k

/-- Action of $\mathrm{E}(y D_q \mid u)$ on $\mathrm{e}_q(a x, v)$ (`cimart.tex:669-683`,
`theo_opeE_exp`), valid for all $u, v$. -/
theorem deformedQExpOp_deformedQExp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q v a x : 𝕜} (u y : 𝕜) (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1)) :
    deformedQExpOp q u y (fun t ↦ QCalculus.deformedQExp q v (a * t)) x = ∑' k : ℕ,
      (u * v) ^ (k.choose 2) * ((a * y) ^ k / TauCeti.qPochhammer q q k) *
        QCalculus.deformedQExp q v (a * v ^ k * x) :=
  deformedQExpOp_eq_tsum q u y _ x ▸ tsum_congr fun k ↦ by
    rw [iterate_chenLiuDeriv_deformedQExp hq hvax k, mul_pow u v, mul_pow a y]; ring

/-- Absolute summability of the series in `deformedQExpOp_deformedQExp`. -/
theorem summable_deformedQExpOp_deformedQExp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v a x y : 𝕜} (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (huvay : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    Summable fun k : ℕ ↦ (u * v) ^ (k.choose 2) * ((a * y) ^ k / TauCeti.qPochhammer q q k) *
      QCalculus.deformedQExp q v (a * v ^ k * x) := by
  let M : ℝ := ∑' m : ℕ, ‖QCalculus.deformedQExpTerm q v (a * x) m‖
  refine Summable.of_norm_bounded
    ((QCalculus.summable_norm_deformedQExpTerm hq huvay).mul_right M) fun k ↦ ?_
  rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [mul_assoc, mul_left_comm (v ^ k) x] using norm_deformedQExp_pow_mul_le hq hvax
    (v ^ k) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) (hvax.elim le_of_lt And.left))

/-- Euler-I operator identity (`cimart.tex:685-688`, `eqn_ope_EI`). -/
theorem deformedQExpOp_inv_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q a x : 𝕜} (u y : 𝕜) (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1) :
    deformedQExpOp q u y (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
      QCalculus.deformedQExp q u (a * y) / TauCeti.qPochhammerInf (a * x) q := by
  obtain ⟨r, hr, hxr, _, hcongr⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hax
  rw [deformedQExpOp_congr_ball hq.le hr hxr hcongr,
    deformedQExpOp_deformedQExp u y hq (Or.inr ⟨norm_one.le, hax⟩)]
  simp only [mul_one, one_pow, QCalculus.deformedQExp_one_mid hq hax, tsum_mul_right,
    div_eq_mul_inv, QCalculus.deformedQExp_eq_tsum]
  exact congrArg (· * (TauCeti.qPochhammerInf (a * x) q)⁻¹)
    (tsum_congr fun k ↦ by rw [QCalculus.deformedQExpTerm_def, div_eq_mul_inv])

/-- Disproof of `cimart.tex:689-698` (`eqn_ope_EII`, $+a y$ vs. $-(a y)$) at
$a = 1, x = 0, y = 1 / 2, u = 1, q = 1 / 2$. -/
theorem deformedQExpOp_qPochhammerInf_cimart_false :
    deformedQExpOp (1 / 2 : ℝ) 1 (1 / 2) (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2)) 0 ≠
      TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) *
        QCalculus.deformedBasicHypergeom ![0, 0] ![(1 : ℝ) * 0] (1 / 2) ((1 / 2) * 1)
          (1 * (1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hLHS : deformedQExpOp (1 / 2 : ℝ) 1 (1 / 2)
      (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2)) 0 ≤ 1 / 2 := by
    rw [show (fun t : ℝ ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2)) = fun t ↦
        QCalculus.deformedQExp (1 / 2) (1 / 2) ((-1) * t) from funext fun t ↦ by
        rw [show (-1 : ℝ) * t = -(1 * t) by ring, QCalculus.deformedQExp_self_mid hq],
      deformedQExpOp_deformedQExp 1 (1 / 2) hq (Or.inl hq), show (∑' k : ℕ,
        (1 * (1 / 2 : ℝ)) ^ (k.choose 2) * (((-1 : ℝ) * (1 / 2)) ^ k /
          TauCeti.qPochhammer (1 / 2) (1 / 2) k) *
          QCalculus.deformedQExp (1 / 2) (1 / 2) ((-1) * (1 / 2) ^ k * 0)) =
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) from by
        rw [← QCalculus.deformedQExp_self_mid hq (1 / 2), QCalculus.deformedQExp_eq_tsum]
        exact tsum_congr fun k ↦ by simp [QCalculus.deformedQExpTerm_def],
      TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2)]
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    linarith [qPochhammerInf_half_le_one (c := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  have hRHS : TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) *
      QCalculus.deformedBasicHypergeom ![0, 0] ![(1 : ℝ) * 0] (1 / 2) ((1 / 2) * 1) (1 * (1 / 2)) =
      QCalculus.deformedQExp (1 / 2 : ℝ) (1 / 2) (1 / 2) := by
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_left, one_mul, mul_one,
      QCalculus.deformedQExp_eq_tsum, QCalculus.deformedBasicHypergeom_def]
    exact tsum_congr fun k ↦ by
      rw [deformedPhi21_zero_term, QCalculus.deformedQExpTerm_def]; simp [div_eq_inv_mul]; ring
  rw [hRHS]; linarith [QCalculus.deformedQExp_half_half_gt_one]

/-- Repaired Euler-II operator identity (`cimart.tex:689-698`, `eqn_ope_EII`) with $-(a y)$. -/
theorem deformedQExpOp_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q a x : 𝕜} (u y : 𝕜) (hq : ‖q‖ < 1) (hax : ∀ k : ℕ, a * x * q ^ k ≠ 1) :
    deformedQExpOp q u y (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      TauCeti.qPochhammerInf (a * x) q *
        QCalculus.deformedBasicHypergeom ![0, 0] ![a * x] q (q * u) (-(a * y)) := by
  rw [show (fun t ↦ TauCeti.qPochhammerInf (a * t) q) =
      fun t ↦ QCalculus.deformedQExp q q ((-a) * t) from funext fun t ↦ by
        rw [show (-a) * t = -(a * t) by ring, QCalculus.deformedQExp_self_mid hq],
    deformedQExpOp_deformedQExp u y hq (Or.inl hq), QCalculus.deformedBasicHypergeom_def,
    ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [show (-a) * q ^ k * x = -(a * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
      qPochhammerInf_split_div hq hax k, deformedPhi21_zero_term, TauCeti.qPochhammer_zero_left,
      show u * q = q * u by ring, show (-a) * y = -(a * y) by ring]
    ring

/-- Repaired Euler-II operator identity (`cimart.tex:689-698`, `eqn_ope_EII`) for
$\lVert a x \rVert < 1$. -/
theorem deformedQExpOp_qPochhammerInf_of_norm_lt_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q a x : 𝕜} (u y : 𝕜) (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1) :
    deformedQExpOp q u y (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      TauCeti.qPochhammerInf (a * x) q *
        QCalculus.deformedBasicHypergeom ![0, 0] ![a * x] q (q * u) (-(a * y)) :=
  deformedQExpOp_qPochhammerInf u y hq fun k h ↦
    ne_of_lt ((norm_pow_mul_lt_one hq hax k).trans_eq (norm_one.symm)) (congrArg norm h)

end MonomialAndExponentialAction

section ProductAction

private noncomputable def prodExpTerm {𝕜 : Type*} [NormedField 𝕜]
    (q u v w a b x y : 𝕜) (k n : ℕ) : 𝕜 :=
  (u * v) ^ (k.choose 2) * (u * w) ^ (n.choose 2) * ((a * y) ^ k / TauCeti.qPochhammer q q k) *
    ((u ^ k * b * y) ^ n / TauCeti.qPochhammer q q n) *
    QCalculus.deformedQExp q v (a * v ^ k * x) *
    QCalculus.deformedQExp q w (b * q ^ k * w ^ n * x)

/-- Absolute summability over `ℕ × ℕ` of the double series in `theo_opeE_prod_exp`
(`cimart.tex:700-715`). -/
theorem summable_deformedQExpOp_mul_deformedQExp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w a b x y : 𝕜} (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (hwbx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖b * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvay : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖a * y‖ < 1))
    (huwby : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    Summable fun p : ℕ × ℕ ↦
      (u * v) ^ (p.1.choose 2) * (u * w) ^ (p.2.choose 2) *
        ((a * y) ^ p.1 / TauCeti.qPochhammer q q p.1) *
        ((u ^ p.1 * b * y) ^ p.2 / TauCeti.qPochhammer q q p.2) *
        QCalculus.deformedQExp q v (a * v ^ p.1 * x) *
        QCalculus.deformedQExp q w (b * q ^ p.1 * w ^ p.2 * x) := by
  let M₁ : ℝ := ∑' m : ℕ, ‖QCalculus.deformedQExpTerm q v (a * x) m‖
  let M₂ : ℝ := ∑' m : ℕ, ‖QCalculus.deformedQExpTerm q w (b * x) m‖
  have hprod := ((QCalculus.summable_norm_deformedQExpTerm hq huvay).mul_of_nonneg
    (QCalculus.summable_norm_deformedQExpTerm hq huwby)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left (M₁ * M₂)
  refine Summable.of_norm_bounded hprod fun ⟨k, n⟩ ↦ ?_
  have h1 : ‖QCalculus.deformedQExp q v (a * v ^ k * x)‖ ≤ M₁ := by
    simpa only [mul_assoc, mul_left_comm (v ^ k) x] using norm_deformedQExp_pow_mul_le hq hvax
      (v ^ k) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) (hvax.elim le_of_lt And.left))
  have h2 : ‖QCalculus.deformedQExp q w (b * q ^ k * w ^ n * x)‖ ≤ M₂ := by
    simpa only [mul_assoc, mul_left_comm (q ^ k * w ^ n) x] using
      norm_deformedQExp_pow_mul_le hq hwbx (q ^ k * w ^ n) (by
        rw [norm_mul, norm_pow, norm_pow]
        exact (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans
            (pow_le_one₀ (norm_nonneg w) (hwbx.elim le_of_lt And.left)))
  rw [show (u * v) ^ (k.choose 2) * (u * w) ^ (n.choose 2) *
        ((a * y) ^ k / TauCeti.qPochhammer q q k) *
        ((u ^ k * b * y) ^ n / TauCeti.qPochhammer q q n) *
        QCalculus.deformedQExp q v (a * v ^ k * x) *
        QCalculus.deformedQExp q w (b * q ^ k * w ^ n * x) =
      u ^ (k * n) * (QCalculus.deformedQExpTerm q (u * v) (a * y) k *
        QCalculus.deformedQExpTerm q (u * w) (b * y) n) *
        QCalculus.deformedQExp q v (a * v ^ k * x) *
        QCalculus.deformedQExp q w (b * q ^ k * w ^ n * x) by
      rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
        show (u ^ k * b * y) ^ n = u ^ (k * n) * (b * y) ^ n by rw [mul_assoc, mul_pow, ← pow_mul]]
      ring, norm_mul, norm_mul, norm_mul, norm_mul]
  have h12 := mul_le_of_le_one_left (by positivity :
    0 ≤ ‖QCalculus.deformedQExpTerm q (u * v) (a * y) k‖ *
      ‖QCalculus.deformedQExpTerm q (u * w) (b * y) n‖)
    ((norm_pow u (k * n)).trans_le (pow_le_one₀ (norm_nonneg u) hu))
  exact (mul_le_mul (mul_le_mul h12 h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma sum_range_prodExpTerm_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w a b x y : 𝕜} (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (hwbx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖b * x‖ < 1)) (m : ℕ) :
    deformedQExpOpTerm q u y
        (fun t ↦ QCalculus.deformedQExp q v (a * t) * QCalculus.deformedQExp q w (b * t)) x m =
      ∑ k ∈ Finset.range (m + 1), prodExpTerm q u v w a b x y k (m - k) := by
  rw [deformedQExpOpTerm_def, iterate_chenLiuDeriv_mul_deformedQExp hq hvax hwbx m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : m.choose 2 = k.choose 2 + (m - k).choose 2 + k * (m - k) := by
    have h := choose_two_add k (m - k); rwa [Nat.add_sub_cancel' hkm] at h
  dsimp only [prodExpTerm]
  rw [show u ^ (m.choose 2) * (y ^ m / TauCeti.qPochhammer q q m) *
      (QAnalogue.qBinom q m k * v ^ (k.choose 2) * w ^ ((m - k).choose 2) * a ^ k * b ^ (m - k) *
        QCalculus.deformedQExp q v (a * v ^ k * x) *
        QCalculus.deformedQExp q w (b * q ^ k * w ^ (m - k) * x)) =
      (QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m) *
        (u ^ (m.choose 2) * y ^ m * v ^ (k.choose 2) * w ^ ((m - k).choose 2) *
          a ^ k * b ^ (m - k) * QCalculus.deformedQExp q v (a * v ^ k * x) *
          QCalculus.deformedQExp q w (b * q ^ k * w ^ (m - k) * x)) by ring,
    qBinom_div_qPochhammer hq hkm, hch, pow_add u, pow_add u,
    show y ^ m = y ^ k * y ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm],
    mul_pow u v, mul_pow u w, mul_pow a y,
    show (u ^ k * b * y) ^ (m - k) = u ^ (k * (m - k)) * b ^ (m - k) * y ^ (m - k) by
      rw [mul_assoc, mul_pow, mul_pow, ← pow_mul, mul_assoc], div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- `HasSum` over `ℕ × ℕ` for `theo_opeE_prod_exp` (`cimart.tex:700-715`). -/
theorem hasSum_deformedQExpOp_mul_deformedQExp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q u v w a b x y : 𝕜} (hq : ‖q‖ < 1)
    (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (hwbx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖b * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvay : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖a * y‖ < 1))
    (huwby : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    HasSum (fun p : ℕ × ℕ ↦ (u * v) ^ (p.1.choose 2) * (u * w) ^ (p.2.choose 2) *
        ((a * y) ^ p.1 / TauCeti.qPochhammer q q p.1) *
        ((u ^ p.1 * b * y) ^ p.2 / TauCeti.qPochhammer q q p.2) *
        QCalculus.deformedQExp q v (a * v ^ p.1 * x) *
        QCalculus.deformedQExp q w (b * q ^ p.1 * w ^ p.2 * x))
      (deformedQExpOp q u y
        (fun t ↦ QCalculus.deformedQExp q v (a * t) * QCalculus.deformedQExp q w (b * t)) x) := by
  have hs := summable_deformedQExpOp_mul_deformedQExp hq hvax hwbx hu huvay huwby
  rw [← show (∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), prodExpTerm q u v w a b x y k (m - k)) =
      deformedQExpOp q u y (fun t ↦
        QCalculus.deformedQExp q v (a * t) * QCalculus.deformedQExp q w (b * t)) x from by
      rw [deformedQExpOp_def]
      exact tsum_congr fun m ↦ (sum_range_prodExpTerm_eq hq hvax hwbx m).symm,
    tsum_diag_eq_tsum_prod (F := prodExpTerm q u v w a b x y) hs]
  exact hs.hasSum

/-- Product $q$-exponential operator identity (`cimart.tex:700-715`, `theo_opeE_prod_exp`). -/
theorem deformedQExpOp_mul_deformedQExp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w a b x y : 𝕜} (hq : ‖q‖ < 1) (hvax : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (hwbx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖b * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvay : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖a * y‖ < 1))
    (huwby : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    deformedQExpOp q u y
        (fun t ↦ QCalculus.deformedQExp q v (a * t) * QCalculus.deformedQExp q w (b * t)) x =
      ∑' k : ℕ, ∑' n : ℕ,
        (u * v) ^ (k.choose 2) * (u * w) ^ (n.choose 2) *
          ((a * y) ^ k / TauCeti.qPochhammer q q k) *
          ((u ^ k * b * y) ^ n / TauCeti.qPochhammer q q n) *
          QCalculus.deformedQExp q v (a * v ^ k * x) *
          QCalculus.deformedQExp q w (b * q ^ k * w ^ n * x) :=
  (hasSum_deformedQExpOp_mul_deformedQExp hq hvax hwbx hu huvay huwby).tsum_eq.symm.trans
    (summable_deformedQExpOp_mul_deformedQExp hq hvax hwbx hu huvay huwby).tsum_prod

end ProductAction

section CorollariesAndRatioTheorem

/-- Corollary 1 (`cimart.tex:717-723`, `coro1`): $v = w = 1$ specialization. -/
theorem deformedQExpOp_inv_qPochhammerInf_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q u x y : 𝕜} (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1)
    (hbx : ‖b * x‖ < 1) (huay : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1))
    (huby : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    deformedQExpOp q u y
        (fun t ↦ (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)⁻¹) x =
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹ * ∑' k : ℕ,
        u ^ (k.choose 2) * (TauCeti.qPochhammer (b * x) q k * (a * y) ^ k /
          TauCeti.qPochhammer q q k) * QCalculus.deformedQExp q u (u ^ k * b * y) := by
  obtain ⟨r₁, hr₁, hxr₁, _, hc₁⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hax
  obtain ⟨r₂, hr₂, hxr₂, _, hc₂⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hbx
  rw [deformedQExpOp_congr_ball hq.le (lt_min hr₁ hr₂) (lt_min hxr₁ hxr₂) (g := fun t ↦
      QCalculus.deformedQExp q 1 (a * t) * QCalculus.deformedQExp q 1 (b * t)) fun t ht ↦ by
      rw [mul_inv, hc₁ t (ht.trans_le (min_le_left _ _)), hc₂ t (ht.trans_le (min_le_right _ _))],
    deformedQExpOp_mul_deformedQExp hq (Or.inr ⟨norm_one.le, hax⟩) (Or.inr ⟨norm_one.le, hbx⟩)
      (huay.elim le_of_lt And.left) (by simpa only [mul_one] using huay)
      (by simpa only [mul_one] using huby), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hbkx : ‖b * q ^ k * x‖ < 1 := by
    rw [show b * q ^ k * x = b * x * q ^ k by ring]; exact norm_pow_mul_lt_one hq hbx k
  have hsplit := inv_qPochhammerInf_split_div hq hbx k
  rw [show b * x * q ^ k = b * q ^ k * x by ring] at hsplit
  simp only [mul_one, one_pow, QCalculus.deformedQExp_one_mid hq hax,
    QCalculus.deformedQExp_one_mid hq hbkx, hsplit, mul_inv]
  rw [QCalculus.deformedQExp_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [QCalculus.deformedQExpTerm_def]; ring

/-- Corollary 2 (`cimart.tex:725-737`, `coro2`, `eqn_coro2`): $v = 1$, $w = q$, $b \mapsto -b$. -/
theorem deformedQExpOp_qPochhammerInf_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q u x y : 𝕜} (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1)
    (hbx : ∀ j : ℕ, b * x * q ^ j ≠ 1) (huay : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    deformedQExpOp q u y
        (fun t ↦ TauCeti.qPochhammerInf (b * t) q / TauCeti.qPochhammerInf (a * t) q) x =
      (TauCeti.qPochhammerInf (b * x) q / TauCeti.qPochhammerInf (a * x) q) * ∑' k : ℕ,
        (u ^ (k.choose 2) * (a * y) ^ k / (TauCeti.qPochhammer q q k *
          TauCeti.qPochhammer (b * x) q k)) *
        QCalculus.deformedBasicHypergeom ![0] ![b * x * q ^ k] q u (u ^ k * b * y) := by
  have hu : ‖u‖ ≤ 1 := huay.elim le_of_lt And.left
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  obtain ⟨r, hr, hxr, _, hc₁⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hax
  rw [deformedQExpOp_congr_ball hq.le hr hxr (g := fun t ↦
      QCalculus.deformedQExp q 1 (a * t) * QCalculus.deformedQExp q q ((-b) * t)) fun t ht ↦ by
      rw [div_eq_mul_inv, mul_comm, hc₁ t ht, show (-b) * t = -(b * t) by ring,
        QCalculus.deformedQExp_self_mid hq],
    deformedQExpOp_mul_deformedQExp hq (Or.inr ⟨norm_one.le, hax⟩) (Or.inl hq) hu
      (by simpa only [mul_one] using huay) (Or.inl huq), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsplit_k := qPochhammerInf_split_div hq hbx k
  simp only [mul_one, one_pow, QCalculus.deformedQExp_one_mid hq hax,
    QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [show (-b) * q ^ k * q ^ n * x = -(b * x * q ^ k * q ^ n) by ring,
      QCalculus.deformedQExp_self_mid hq,
      qPochhammerInf_split_div hq (fun n h ↦ hbx (k + n) (by rwa [pow_add, ← mul_assoc])) n,
      hsplit_k, deformedPhi11_zero_term, show u ^ k * (-b) * y = -(u ^ k * b * y) by ring,
      neg_pow (u ^ k * b * y) n]; ring

/-- Disproof of `cimart.tex:739-745` (`coro3`, `eqn_coro2b`, missing numerator factor
$(b x; q)_k$) at $a = 1/2, b = 1/2, x = 1, y = -1/2, u = 1, q = 1/2$. -/
theorem deformedQExpOp_qPochhammerInf_div_cimart_false :
    deformedQExpOp (1 / 2 : ℝ) 1 (-(1 / 2))
        (fun t ↦ TauCeti.qPochhammerInf ((1 / 2) * t) (1 / 2) /
          TauCeti.qPochhammerInf ((1 / 2) * t) (1 / 2)) 1 ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1) (1 / 2) /
          TauCeti.qPochhammerInf ((1 / 2) * 1) (1 / 2)) *
        ∑' k : ℕ, (1 * (1 / 2 : ℝ)) ^ (k.choose 2) * (-(1 / 2) * -(1 / 2)) ^ k /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) k *
              TauCeti.qPochhammer ((1 / 2) * 1) (1 / 2) k) *
            QCalculus.deformedQExp (1 / 2) 1 ((1 : ℝ) ^ k * (1 / 2) * -(1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hLHS : deformedQExpOp (1 / 2 : ℝ) 1 (-(1 / 2))
      (fun t ↦ TauCeti.qPochhammerInf ((1 / 2) * t) (1 / 2) /
        TauCeti.qPochhammerInf ((1 / 2) * t) (1 / 2)) 1 = 1 := by
    rw [deformedQExpOp_congr_ball (r := (2 : ℝ)) hq.le (by norm_num) (by norm_num) (f := _)
      (g := fun _ ↦ 1) fun t ht ↦ div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith)),
      deformedQExpOp_const]
  have h12_pos := qPochhammerInf_half_pos (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hpos_inf := qPochhammerInf_half_pos (c := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have h0_le : ∀ k : ℕ, 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := fun k ↦
    (TauCeti.qPochhammer_pos (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) k).le
  have hnorm_E : ∀ k : ℕ, ‖(-1 : ℝ) ^ k * (1 / 2) ^ (k.choose 2) * (-(1 / 4)) ^ k /
        TauCeti.qPochhammer (1 / 2) (1 / 2) k‖ =
      (1 / 2 : ℝ) ^ (k.choose 2) * (1 / 4) ^ k / TauCeti.qPochhammer (1 / 2) (1 / 2) k := fun k ↦ by
    rw [norm_div, Real.norm_of_nonneg (h0_le k), norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    norm_num
  let R : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) ^ (k.choose 2) * (1 / 4) ^ k / (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k) ^ 2
  have hsum_R : Summable R := by
    let M : ℝ := (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((QCalculus.summable_norm_euler_qPochhammerInf hq (-(1 / 4 : ℝ))).mul_left M)
    have hq_ge : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := by
      have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (1 / 2 : ℝ) k]
      exact mul_le_of_le_one_right (h0_le k)
        (qPochhammerInf_half_le_one (by positivity) (by linarith))
    rw [hnorm_E k]; dsimp only [R]; rw [sq, ← div_div, mul_comm M, div_eq_mul_inv (_ / _)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h12_pos hq_ge) (div_nonneg (by positivity) (h0_le k))
  have hRHS_eq : (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1) (1 / 2) /
        TauCeti.qPochhammerInf ((1 / 2) * 1) (1 / 2)) *
      ∑' k : ℕ, (1 * (1 / 2 : ℝ)) ^ (k.choose 2) * (-(1 / 2) * -(1 / 2)) ^ k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer ((1 / 2) * 1) (1 / 2) k) *
          QCalculus.deformedQExp (1 / 2) 1 ((1 : ℝ) ^ k * (1 / 2) * -(1 / 2)) =
      (TauCeti.qPochhammerInf (-(1 / 4 : ℝ)) (1 / 2))⁻¹ * ∑' k : ℕ, R k := by
    rw [div_self (by simpa using h12_pos.ne'), one_mul, mul_comm (TauCeti.qPochhammerInf _ _)⁻¹,
      ← tsum_mul_right]
    exact tsum_congr fun k ↦ by
      rw [one_pow, one_mul, show (1 / 2 : ℝ) * -(1 / 2) = -(1 / 4) by norm_num,
        QCalculus.deformedQExp_one_mid hq (by norm_num)]
      dsimp only [R]; norm_num [sq]
  have hEul_lt : TauCeti.qPochhammerInf (-(1 / 4 : ℝ)) (1 / 2) < ∑' k : ℕ, R k := by
    rw [show TauCeti.qPochhammerInf (-(1 / 4 : ℝ)) (1 / 2) = ∑' k : ℕ,
        (1 / 2 : ℝ) ^ (k.choose 2) * (1 / 4) ^ k / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k from by
      rw [← QCalculus.tsum_euler_qPochhammerInf hq (-(1 / 4 : ℝ))]
      exact tsum_congr fun k ↦ by
        rw [show (-(1 / 4 : ℝ)) = (-1 : ℝ) * (1 / 4) by norm_num, mul_pow, ← mul_assoc,
          mul_right_comm ((-1 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k.choose 2)), ← mul_pow]; norm_num]
    refine ((QCalculus.summable_norm_euler_qPochhammerInf hq (-(1 / 4 : ℝ))).congr
        hnorm_E).tsum_lt_tsum (fun k ↦ ?_) (i := 1) (by dsimp only [R]; simp; norm_num) hsum_R
    have h0 : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k :=
      TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) k
    have hle1 := qPochhammer_half_le_one (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num) k
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h0) (by nlinarith)
  rw [hLHS, hRHS_eq, ← div_eq_inv_mul]
  exact ne_of_lt ((lt_div_iff₀ hpos_inf).mpr (by simpa only [one_mul] using hEul_lt))

/-- Repaired Corollary 3 (`cimart.tex:739-745`, `coro3`, `eqn_coro2b`) with $(b x; q)_k$
restored in the numerator. -/
theorem deformedQExpOp_qPochhammerInf_div' {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q u x y : 𝕜} (hq : ‖q‖ < 1) (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1)
    (hbx : ‖b * x‖ < 1) (huby : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    deformedQExpOp q u y
        (fun t ↦ TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf (b * t) q) x =
      (TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammerInf (b * x) q) *
        ∑' k : ℕ, (u * q) ^ (k.choose 2) *
          (TauCeti.qPochhammer (b * x) q k * (-a * y) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
          QCalculus.deformedQExp q u (u ^ k * b * y) := by
  have hu : ‖u‖ ≤ 1 := huby.elim le_of_lt And.left
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  obtain ⟨r, hr, hxr, _, hc₁⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hbx
  rw [deformedQExpOp_congr_ball hq.le hr hxr (g := fun t ↦
      QCalculus.deformedQExp q q ((-a) * t) * QCalculus.deformedQExp q 1 (b * t)) fun t ht ↦ by
      rw [div_eq_mul_inv, hc₁ t ht, show (-a) * t = -(a * t) by ring,
        QCalculus.deformedQExp_self_mid hq],
    deformedQExpOp_mul_deformedQExp hq (Or.inl hq) (Or.inr ⟨norm_one.le, hbx⟩) hu
      (Or.inl huq) (by simpa only [mul_one] using huby), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hbkx : ‖b * q ^ k * x‖ < 1 := by
    rw [show b * q ^ k * x = b * x * q ^ k by ring]; exact norm_pow_mul_lt_one hq hbx k
  have hsplit_b := inv_qPochhammerInf_split_div hq hbx k
  rw [show b * x * q ^ k = b * q ^ k * x by ring] at hsplit_b
  simp only [mul_one, one_pow, show (-a) * q ^ k * x = -(a * x * q ^ k) by ring,
    QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_one_mid hq hbkx,
    qPochhammerInf_split_div hq hax k, hsplit_b]
  rw [QCalculus.deformedQExp_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [QCalculus.deformedQExpTerm_def]; ring

/-- Theorem `theo_oper_ax/bx` (`cimart.tex:747-784`). -/
theorem deformedQExpOp_qPochhammerInf_div_eq_deformedPhi21 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : 𝕜) {b q x : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1) (hbx : ‖b * x‖ < 1)
    (hax : ∀ k : ℕ, a * x * q ^ k ≠ 1) (u y : 𝕜) :
    deformedQExpOp q u y
        (fun t ↦ TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf (b * t) q) x =
      (TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammerInf (b * x) q) *
        QCalculus.deformedBasicHypergeom ![a / b, 0] ![a * x] q u (b * y) := by
  obtain ⟨r, hr, hxr, hbt, _⟩ := inv_qPochhammerInf_eq_deformedQExp_ball hq hbx
  let c : ℕ → 𝕜 := fun m ↦ (TauCeti.qPochhammer (a / b) q m / TauCeti.qPochhammer q q m) * b ^ m
  have hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m := fun t ht ↦
    (QCalculus.summable_norm_qBinomial_term (a / b) hq (hbt t ht)).congr fun m ↦ by
      simp only [c, norm_mul, norm_pow, mul_pow]; ring
  have hf : ∀ t : 𝕜, ‖t‖ < r →
      TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf (b * t) q = ∑' m : ℕ, c m * t ^ m :=
    fun t ht ↦ by
      have hqb := QCalculus.tsum_qBinomial (a / b) hq (hbt t ht)
      rw [show a / b * (b * t) = a * t by field_simp [hb0]] at hqb
      rw [← hqb]; exact tsum_congr fun m ↦ by simp only [c, mul_pow]; ring
  have hderiv : ∀ n : ℕ, (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ TauCeti.qPochhammerInf (a * t) q / TauCeti.qPochhammerInf (b * t) q) x =
      TauCeti.qPochhammer (a / b) q n * b ^ n *
        (TauCeti.qPochhammerInf (a * q ^ n * x) q / TauCeti.qPochhammerInf (b * x) q) := by
    intro n
    rw [(QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf n).2 x hxr]
    have hterm : ∀ m : ℕ,
        (QAnalogue.qBinom q (m + n) n * TauCeti.qPochhammer q q n * c (m + n)) * x ^ m =
          (TauCeti.qPochhammer (a / b) q n * b ^ n) *
            (TauCeti.qPochhammer (a * q ^ n / b) q m / TauCeti.qPochhammer q q m * (b * x) ^ m) :=
      fun m ↦ by
        have hbin := qBinom_div_qPochhammer hq (Nat.le_add_left n m)
        rw [Nat.add_sub_cancel] at hbin
        rw [show (QAnalogue.qBinom q (m + n) n * TauCeti.qPochhammer q q n * c (m + n)) * x ^ m =
            (TauCeti.qPochhammer q q n * (QAnalogue.qBinom q (m + n) n / TauCeti.qPochhammer q q
              (m + n))) * (TauCeti.qPochhammer (a / b) q (n + m) * b ^ (n + m) * x ^ m) by
            dsimp only [c]; rw [Nat.add_comm m n]; ring,
          hbin, ← mul_assoc (TauCeti.qPochhammer q q n),
          mul_inv_cancel₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n), one_mul,
          TauCeti.qPochhammer_add, pow_add, show a / b * q ^ n = a * q ^ n / b by ring,
          mul_pow b x m, div_eq_mul_inv]; ring
    rw [tsum_congr hterm, tsum_mul_left, QCalculus.tsum_qBinomial (a * q ^ n / b) hq hbx,
      show a * q ^ n / b * (b * x) = a * q ^ n * x by field_simp [hb0]]
  rw [deformedQExpOp_eq_tsum, QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [hderiv n, show a * q ^ n * x = a * x * q ^ n by ring, qPochhammerInf_split_div hq hax n,
      deformedPhi21_zero_term, mul_pow b y n]; ring

/-- Corollary 4 (`cimart.tex:786-798`, `coro4`): $v = w = q$, $a \mapsto -a$, $b \mapsto -b$. -/
theorem deformedQExpOp_qPochhammerInf_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q u x y : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (hbx : ∀ j : ℕ, b * x * q ^ j ≠ 1) :
    deformedQExpOp q u y
        (fun t ↦ TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) x =
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q) *
        ∑' k : ℕ, ((q * u) ^ (k.choose 2) * (-a * y) ^ k /
          (TauCeti.qPochhammer (a * x) q k * TauCeti.qPochhammer (b * x) q k *
            TauCeti.qPochhammer q q k)) *
          QCalculus.deformedBasicHypergeom ![0] ![b * x * q ^ k] q u (u ^ k * b * y) := by
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  rw [show (fun t ↦ TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) = fun t ↦
      QCalculus.deformedQExp q q ((-a) * t) * QCalculus.deformedQExp q q ((-b) * t) from funext
      fun t ↦ by rw [show (-a) * t = -(a * t) by ring, show (-b) * t = -(b * t) by ring,
        QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_self_mid hq],
    deformedQExpOp_mul_deformedQExp hq (Or.inl hq) (Or.inl hq) hu (Or.inl huq) (Or.inl huq),
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsplit_b := qPochhammerInf_split_div hq hbx k
  simp only [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [show (-a) * q ^ k * x = -(a * x * q ^ k) by ring,
      show (-b) * q ^ k * q ^ n * x = -(b * x * q ^ k * q ^ n) by ring,
      QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_self_mid hq,
      qPochhammerInf_split_div hq hax k,
      qPochhammerInf_split_div hq (fun n h ↦ hbx (k + n) (by rwa [pow_add, ← mul_assoc])) n,
      hsplit_b, deformedPhi11_zero_term, show u ^ k * (-b) * y = -(u ^ k * b * y) by ring,
      neg_pow (u ^ k * b * y) n, show u * q = q * u by ring]; ring

end CorollariesAndRatioTheorem

end Papers.arxiv_2409_06878
