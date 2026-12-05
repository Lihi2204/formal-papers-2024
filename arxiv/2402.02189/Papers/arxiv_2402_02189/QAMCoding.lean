module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.ChannelModel
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
# Square QAM Modulation and Maximum-Error Random Coding with Expurgation

This module formalizes square $L \times L$ QAM modulation, measurable nearest-grid hard-decision
demodulation on `ℂ`, Hamming-ball counting, a finite-product Chebyshev concentration bound, and
maximum-error random coding with expurgation over memoryless discrete-erasure channels.
-/

public section

namespace Papers.arxiv_2402_02189

open scoped BigOperators

/-! ### 1. Square $L \times L$ QAM Constellation and Hard-Decision Demodulator -/

section QAMConstellation

/-- Square $L \times L$ QAM constellation symbol at grid coordinates `u = (u₁, u₂)` with grid
spacing `Δ`: `Δ * u₁ + (Δ * u₂) * I`. -/
def qamSymbol (L : ℕ) (Δ : ℝ) (u : Fin L × Fin L) : ℂ :=
  ((Δ * (u.1.1 : ℝ) : ℝ) : ℂ) + ((Δ * (u.2.1 : ℝ) : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `qamSymbol`. -/
lemma qamSymbol_def (L : ℕ) (Δ : ℝ) (u : Fin L × Fin L) :
    qamSymbol L Δ u =
      ((Δ * (u.1.1 : ℝ) : ℝ) : ℂ) + ((Δ * (u.2.1 : ℝ) : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Canonical equivalence indexing the $L \times L$ QAM grid `Fin L × Fin L` by `Fin (L * L)`. -/
noncomputable def qamGridEquiv (L : ℕ) : Fin L × Fin L ≃ Fin (L * L) :=
  (Fintype.equivFin (Fin L × Fin L)).trans
    (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv

/-- Definitional unfolding of `qamGridEquiv`. -/
lemma qamGridEquiv_def (L : ℕ) :
    qamGridEquiv L =
      (Fintype.equivFin (Fin L × Fin L)).trans
        (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv := by
  rfl

/-- Squared Euclidean norm bound for any symbol in the $L \times L$ QAM constellation with
spacing `Δ ≥ 0`. -/
theorem norm_sq_qamSymbol_le (L : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (u : Fin L × Fin L) :
    ‖qamSymbol L Δ u‖ ^ 2 ≤ 2 * Δ ^ 2 * (L : ℝ) ^ 2 := by
  rw [qamSymbol_def, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 : Δ * (u.1.1 : ℝ) ≤ Δ * (L : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_lt u.1.2)) hΔ
  have h2 : Δ * (u.2.1 : ℝ) ≤ Δ * (L : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_lt u.2.2)) hΔ
  have h1_nn : 0 ≤ Δ * (u.1.1 : ℝ) := mul_nonneg hΔ (Nat.cast_nonneg _)
  have h2_nn : 0 ≤ Δ * (u.2.1 : ℝ) := mul_nonneg hΔ (Nat.cast_nonneg _)
  nlinarith

/-- Coordinate-wise nearest-grid hard-decision demodulator onto `{0, ..., L - 1}` for grid
spacing `Δ`. -/
noncomputable def qamDemodCoord (L : ℕ) (hL : 0 < L) (Δ : ℝ) (x : ℝ) : Fin L :=
  ⟨min (L - 1) (Int.toNat (Int.floor (x / Δ + 1 / 2))), by omega⟩

/-- Definitional unfolding of `qamDemodCoord`. -/
lemma qamDemodCoord_def (L : ℕ) (hL : 0 < L) (Δ : ℝ) (x : ℝ) :
    qamDemodCoord L hL Δ x =
      ⟨min (L - 1) (Int.toNat (Int.floor (x / Δ + 1 / 2))), by omega⟩ := by
  rfl

/-- Nearest-grid hard-decision demodulator on `ℂ` for the $L \times L$ QAM constellation with
grid spacing `Δ`. -/
noncomputable def qamDemod (L : ℕ) (hL : 0 < L) (Δ : ℝ) (z : ℂ) : Fin L × Fin L :=
  (qamDemodCoord L hL Δ z.re, qamDemodCoord L hL Δ z.im)

/-- Definitional unfolding of `qamDemod`. -/
lemma qamDemod_def (L : ℕ) (hL : 0 < L) (Δ : ℝ) (z : ℂ) :
    qamDemod L hL Δ z = (qamDemodCoord L hL Δ z.re, qamDemodCoord L hL Δ z.im) := by
  rfl

private lemma measurable_qamDemodCoord (L : ℕ) (hL : 0 < L) (Δ : ℝ) :
    Measurable (qamDemodCoord L hL Δ) := by
  have hlin : Measurable (fun x : ℝ ↦ x / Δ + 1 / 2) := by fun_prop
  have hfloor : Measurable (fun x : ℝ ↦ Int.floor (x / Δ + 1 / 2)) :=
    Int.measurable_floor.comp hlin
  have hfin : Measurable (fun n : ℤ ↦ (⟨min (L - 1) (Int.toNat n), by omega⟩ : Fin L)) :=
    measurable_of_countable _
  have hEq : qamDemodCoord L hL Δ =
      (fun n : ℤ ↦ (⟨min (L - 1) (Int.toNat n), by omega⟩ : Fin L)) ∘
        (fun x : ℝ ↦ Int.floor (x / Δ + 1 / 2)) := funext fun x ↦ qamDemodCoord_def L hL Δ x
  rw [hEq]
  exact hfin.comp hfloor

/-- The hard-decision QAM demodulator `qamDemod L hL Δ` is Borel measurable on `ℂ`. -/
theorem measurable_qamDemod (L : ℕ) (hL : 0 < L) (Δ : ℝ) : Measurable (qamDemod L hL Δ) := by
  have hre : Measurable (fun z : ℂ ↦ qamDemodCoord L hL Δ z.re) :=
    (measurable_qamDemodCoord L hL Δ).comp Complex.continuous_re.measurable
  have him : Measurable (fun z : ℂ ↦ qamDemodCoord L hL Δ z.im) :=
    (measurable_qamDemodCoord L hL Δ).comp Complex.continuous_im.measurable
  have hEq : qamDemod L hL Δ =
      fun z : ℂ ↦ (qamDemodCoord L hL Δ z.re, qamDemodCoord L hL Δ z.im) :=
    funext fun z ↦ qamDemod_def L hL Δ z
  rw [hEq]
  exact hre.prodMk him

private lemma qamDemodCoord_add_eq (L : ℕ) (hL : 0 < L) {Δ : ℝ} (hΔ : 0 < Δ)
    {k : ℕ} (hk : k < L) {r : ℝ} (hr : r ^ 2 < (Δ / 2) ^ 2) :
    qamDemodCoord L hL Δ (Δ * (k : ℝ) + r) = ⟨k, hk⟩ := by
  obtain ⟨hr1, hr2⟩ := abs_lt_of_sq_lt_sq' hr (by positivity)
  have hdiv1 : -(1 / 2 : ℝ) < r / Δ := by rw [lt_div_iff₀ hΔ]; linarith
  have hdiv2 : r / Δ < (1 / 2 : ℝ) := by rw [div_lt_iff₀ hΔ]; linarith
  have harg : (Δ * (k : ℝ) + r) / Δ + 1 / 2 = (k : ℝ) + (r / Δ + 1 / 2) := by
    have hΔ0 : Δ ≠ 0 := hΔ.ne'; field_simp; ring
  have hfl : Int.floor ((Δ * (k : ℝ) + r) / Δ + 1 / 2) = (k : ℤ) := by
    rw [harg, Int.floor_eq_iff]; exact ⟨by norm_cast; linarith, by push_cast; linarith⟩
  rw [qamDemodCoord_def]; ext; simp only [hfl, Int.toNat_natCast]
  exact Nat.min_eq_right (by omega)

/-- Correct hard-decision QAM demodulation whenever the additive noise `e` satisfies
`‖e‖ ^ 2 < (Δ / 2) ^ 2`. -/
theorem qamDemod_eq_of_norm_sq_lt (L : ℕ) (hL : 0 < L) {Δ : ℝ} (hΔ : 0 < Δ)
    (u : Fin L × Fin L) {e : ℂ} (he : ‖e‖ ^ 2 < (Δ / 2) ^ 2) :
    qamDemod L hL Δ (qamSymbol L Δ u + e) = u := by
  have hnorm : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_sq : e.re ^ 2 < (Δ / 2) ^ 2 := by linarith [sq_nonneg e.im]
  have him_sq : e.im ^ 2 < (Δ / 2) ^ 2 := by linarith [sq_nonneg e.re]
  have hre_val : (qamSymbol L Δ u + e).re = Δ * (u.1.1 : ℝ) + e.re := by simp [qamSymbol_def]
  have him_val : (qamSymbol L Δ u + e).im = Δ * (u.2.1 : ℝ) + e.im := by simp [qamSymbol_def]
  rw [qamDemod_def, hre_val, him_val]
  exact Prod.ext (qamDemodCoord_add_eq L hL hΔ u.1.2 hre_sq)
    (qamDemodCoord_add_eq L hL hΔ u.2.2 him_sq)

end QAMConstellation

/-! ### 2. Hamming Mismatch Count and Ball Cardinality Bound -/

section HammingBall

/-- Number of coordinates `b : Fin n` where `y b ≠ some (c b)`. -/
def hammingMismatch {Q n : ℕ} (c : Fin n → Fin Q) (y : Fin n → Option (Fin Q)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun b ↦ y b ≠ some (c b)).card

/-- Definitional unfolding of `hammingMismatch`. -/
lemma hammingMismatch_def {Q n : ℕ} (c : Fin n → Fin Q) (y : Fin n → Option (Fin Q)) :
    hammingMismatch c y =
      ((Finset.univ : Finset (Fin n)).filter fun b ↦ y b ≠ some (c b)).card := by
  rfl

private def mismatchSet {Q n : ℕ} (c : Fin n → Fin Q) (y : Fin n → Option (Fin Q)) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun b ↦ y b ≠ some (c b)

/-- Hamming ball cardinality bound: for `Q ≥ 1`, the number of codewords `c : Fin n → Fin Q`
within `hammingMismatch c y ≤ k` of a received word `y` is at most `2 ^ n * Q ^ k`. -/
theorem card_hammingBall_le {Q n k : ℕ} (hQ : 1 ≤ Q) (y : Fin n → Option (Fin Q)) :
    ((Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ hammingMismatch c y ≤ k).card ≤
      2 ^ n * Q ^ k := by
  let ball : Finset (Fin n → Fin Q) :=
    (Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ hammingMismatch c y ≤ k
  let powK : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ S.card ≤ k
  have hsub : ball ⊆ powK.biUnion fun S ↦
      (Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ mismatchSet c y = S := by
    intro c hc; rw [Finset.mem_filter] at hc
    refine Finset.mem_biUnion.mpr ⟨mismatchSet c y, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
    simpa [hammingMismatch_def, mismatchSet] using hc.2
  have hfiber : ∀ S ∈ powK,
      ((Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ mismatchSet c y = S).card ≤
        Q ^ k := by
    intro S hS; rw [Finset.mem_filter] at hS
    let fiber : Finset (Fin n → Fin Q) :=
      (Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ mismatchSet c y = S
    have hinj : Set.InjOn (fun (c : Fin n → Fin Q) (i : S) ↦ c i.1)
        (fiber : Set (Fin n → Fin Q)) := by
      intro c₁ hc₁ c₂ hc₂ h_eq; rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂; ext b
      by_cases hb : b ∈ S
      · exact congrArg Fin.val (congrFun h_eq ⟨b, hb⟩)
      · have hb₁ : b ∉ mismatchSet c₁ y := hc₁.2 ▸ hb
        have hb₂ : b ∉ mismatchSet c₂ y := hc₂.2 ▸ hb
        simp only [mismatchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb₁ hb₂
        exact congrArg Fin.val (Option.some.inj (hb₁.symm.trans hb₂))
    have hcard_le : fiber.card ≤ (Finset.univ : Finset (S → Fin Q)).card :=
      Finset.card_le_card_of_injOn (fun c i ↦ c i.1) (fun _ _ ↦ Finset.mem_univ _) hinj
    have huniv_card : (Finset.univ : Finset (S → Fin Q)).card = Q ^ S.card := by simp
    exact hcard_le.trans (huniv_card ▸ Nat.pow_le_pow_right hQ hS.2)
  calc
    ball.card ≤ (powK.biUnion fun S ↦
        (Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ mismatchSet c y = S).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ S ∈ powK,
        ((Finset.univ : Finset (Fin n → Fin Q)).filter fun c ↦ mismatchSet c y = S).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ powK, Q ^ k := Finset.sum_le_sum hfiber
    _ = powK.card * Q ^ k := by simp
    _ ≤ (Finset.univ : Finset (Fin n)).powerset.card * Q ^ k := by
      gcongr; exact Finset.filter_subset _ _
    _ = 2 ^ n * Q ^ k := by simp

end HammingBall

/-! ### 3. Finite-Product Chebyshev Mismatch Bound -/

section ChebyshevMismatch

private lemma prod_update_two_eq {α : Type*} [Fintype α]
    (f g : α → ℝ) {a₁ a₂ : α} (ha : a₁ ≠ a₂) (r₁ r₂ : ℝ)
    (hg1 : g a₁ = f a₁ * r₁) (hg2 : g a₂ = f a₂ * r₂)
    (hrest : ∀ a, a ≠ a₁ → a ≠ a₂ → g a = f a) :
    (∏ a : α, g a) = (∏ a : α, f a) * (r₁ * r₂) := by
  classical
  have ha₂' : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₂⟩
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a₁),
    ← Finset.mul_prod_erase (Finset.univ.erase a₁) g ha₂',
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a₁),
    ← Finset.mul_prod_erase (Finset.univ.erase a₁) f ha₂']
  have hprod_rest :
      (∏ a ∈ (Finset.univ.erase a₁).erase a₂, g a) =
        ∏ a ∈ (Finset.univ.erase a₁).erase a₂, f a :=
    Finset.prod_congr rfl fun a ha_mem ↦
      hrest a (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
        (Finset.mem_erase.mp ha_mem).1
  rw [hg1, hg2, hprod_rest]; ring

private lemma prod_update_one_eq {α : Type*} [Fintype α]
    (f g : α → ℝ) (a₁ : α) (r₁ : ℝ) (hg1 : g a₁ = f a₁ * r₁)
    (hrest : ∀ a, a ≠ a₁ → g a = f a) :
    (∏ a : α, g a) = (∏ a : α, f a) * r₁ := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a₁),
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a₁)]
  have hprod_rest : (∏ a ∈ Finset.univ.erase a₁, g a) = ∏ a ∈ Finset.univ.erase a₁, f a :=
    Finset.prod_congr rfl fun a ha_mem ↦ hrest a (Finset.mem_erase.mp ha_mem).1
  rw [hg1, hprod_rest]; ring

/-- Finite-product Chebyshev tail bound for Hamming mismatches on a memoryless channel `W`
whose single-letter error probability is at most `q > 0`. -/
theorem chebyshev_mismatch_prob_le {Q n : ℕ} (hn : 1 ≤ n)
    (W : Fin Q → Option (Fin Q) → ℝ) (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_sum : ∀ x, ∑ y : Option (Fin Q), W x y = 1) {q : ℝ} (hq : 0 < q)
    (hW_err : ∀ x, ∑ y ∈ Finset.univ.filter (fun y : Option (Fin Q) ↦ y ≠ some x), W x y ≤ q)
    (c : Fin n → Fin Q) :
    ∑ y ∈ Finset.univ.filter
      (fun y : Fin n → Option (Fin Q) ↦ (2 * q * (n : ℝ)) < (hammingMismatch c y : ℝ)),
      (∏ b : Fin n, W (c b) (y b)) ≤ 1 / (q ^ 2 * (n : ℝ)) := by
  let ind : Fin n → Option (Fin Q) → ℝ := fun b z ↦ if z ≠ some (c b) then 1 else 0
  let p : Fin n → ℝ := fun b ↦
    ∑ z ∈ Finset.univ.filter (fun z : Option (Fin Q) ↦ z ≠ some (c b)), W (c b) z
  have hsum_ind : ∀ b : Fin n, ∑ z : Option (Fin Q), W (c b) z * ind b z = p b := fun b ↦ by
    dsimp [p]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by dsimp [ind]; split_ifs <;> ring
  have hp_le_one : ∀ b : Fin n, p b ≤ 1 := fun b ↦ by
    calc
      p b = ∑ z : Option (Fin Q), W (c b) z * ind b z := (hsum_ind b).symm
      _ ≤ ∑ z : Option (Fin Q), W (c b) z := Finset.sum_le_sum fun z _ ↦
        mul_le_of_le_one_right (hW_nn (c b) z) (by dsimp [ind]; split_ifs <;> norm_num)
      _ = 1 := hW_sum (c b)
  have hm1 : ∀ b : Fin n, ∑ z : Option (Fin Q), W (c b) z * (ind b z - p b) = 0 := fun b ↦ by
    have hexp : ∀ z : Option (Fin Q),
        W (c b) z * (ind b z - p b) = W (c b) z * ind b z - p b * W (c b) z := fun z ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind b, hW_sum (c b)]; ring
  have hm2 : ∀ b : Fin n, ∑ z : Option (Fin Q), W (c b) z * (ind b z - p b) ^ 2 ≤ 1 := fun b ↦ by
    have hexp : ∀ z : Option (Fin Q), W (c b) z * (ind b z - p b) ^ 2 =
        (1 - 2 * p b) * (W (c b) z * ind b z) + p b ^ 2 * W (c b) z := fun z ↦ by
      have hind_sq : ind b z ^ 2 = ind b z := by dsimp [ind]; split_ifs <;> norm_num
      calc
        W (c b) z * (ind b z - p b) ^ 2
            = W (c b) z * (ind b z ^ 2 - 2 * p b * ind b z + p b ^ 2) := by ring
        _ = (1 - 2 * p b) * (W (c b) z * ind b z) + p b ^ 2 * W (c b) z := by rw [hind_sq]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ind b, hW_sum (c b)]
    have hp_nn : 0 ≤ p b := Finset.sum_nonneg fun z _ ↦ hW_nn (c b) z
    nlinarith [hp_le_one b]
  have hcov : ∀ b₁ b₂ : Fin n,
      ∑ y : Fin n → Option (Fin Q),
        (∏ b : Fin n, W (c b) (y b)) * ((ind b₁ (y b₁) - p b₁) * (ind b₂ (y b₂) - p b₂)) ≤
        if b₁ = b₂ then 1 else 0 := by
    intro b₁ b₂
    by_cases hb : b₁ = b₂
    · subst hb; rw [ite_eq_left rfl]
      let g : Fin n → Option (Fin Q) → ℝ := fun b z ↦
        if b = b₁ then W (c b) z * (ind b z - p b) ^ 2 else W (c b) z
      have hprod : ∀ y : Fin n → Option (Fin Q),
          (∏ b : Fin n, W (c b) (y b)) * ((ind b₁ (y b₁) - p b₁) * (ind b₁ (y b₁) - p b₁)) =
            ∏ b : Fin n, g b (y b) := fun y ↦
        (prod_update_one_eq (fun b ↦ W (c b) (y b)) (fun b ↦ g b (y b)) b₁
          ((ind b₁ (y b₁) - p b₁) * (ind b₁ (y b₁) - p b₁))
          (by dsimp [g]; rw [ite_eq_left rfl]; ring)
          (fun b hne ↦ by dsimp [g]; exact ite_eq_right hne)).symm
      rw [Finset.sum_congr rfl fun y _ ↦ hprod y, (Fintype.prod_sum g).symm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁)]
      have hrest_one : (∏ b ∈ Finset.univ.erase b₁, ∑ z : Option (Fin Q), g b z) = 1 :=
        Finset.prod_eq_one fun b hmem ↦ by
          dsimp [g]; simp_rw [ite_eq_right (Finset.mem_erase.mp hmem).1]
          exact hW_sum (c b)
      have hb₁_eq : (∑ z : Option (Fin Q), g b₁ z) =
          ∑ z : Option (Fin Q), W (c b₁) z * (ind b₁ z - p b₁) ^ 2 := by
        dsimp [g]; simp only [↓reduceIte]
      rw [hrest_one, mul_one, hb₁_eq]; exact hm2 b₁
    · rw [ite_eq_right hb]
      let g : Fin n → Option (Fin Q) → ℝ := fun b z ↦
        if b = b₁ then W (c b) z * (ind b z - p b)
        else if b = b₂ then W (c b) z * (ind b z - p b) else W (c b) z
      have hprod : ∀ y : Fin n → Option (Fin Q),
          (∏ b : Fin n, W (c b) (y b)) * ((ind b₁ (y b₁) - p b₁) * (ind b₂ (y b₂) - p b₂)) =
            ∏ b : Fin n, g b (y b) := fun y ↦
        (prod_update_two_eq (fun b ↦ W (c b) (y b)) (fun b ↦ g b (y b)) hb
          (ind b₁ (y b₁) - p b₁) (ind b₂ (y b₂) - p b₂)
          (by dsimp [g]; exact ite_eq_left rfl)
          (by dsimp [g]; rw [ite_eq_right (Ne.symm hb), ite_eq_left rfl])
          (fun b h1 h2 ↦ by
            dsimp [g]; rw [ite_eq_right h1, ite_eq_right h2])).symm
      rw [Finset.sum_congr rfl fun y _ ↦ hprod y, (Fintype.prod_sum g).symm]
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ b₁) (by
        have hg1 : ∀ z, g b₁ z = W (c b₁) z * (ind b₁ z - p b₁) := fun z ↦ by
          dsimp [g]; exact ite_eq_left rfl
        rw [Finset.sum_congr rfl fun z _ ↦ hg1 z]; exact hm1 b₁))
  have hvar : ∑ y : Fin n → Option (Fin Q),
      (∏ b : Fin n, W (c b) (y b)) * (∑ b : Fin n, (ind b (y b) - p b)) ^ 2 ≤ (n : ℝ) := by
    have hexp : ∀ y : Fin n → Option (Fin Q),
        (∏ b : Fin n, W (c b) (y b)) * (∑ b : Fin n, (ind b (y b) - p b)) ^ 2 =
          ∑ b₁ : Fin n, ∑ b₂ : Fin n,
            (∏ b : Fin n, W (c b) (y b)) *
              ((ind b₁ (y b₁) - p b₁) * (ind b₂ (y b₂) - p b₂)) := fun y ↦ by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y _ ↦ hexp y, Finset.sum_comm]
    have hswap : ∀ b₁ : Fin n,
        (∑ y : Fin n → Option (Fin Q), ∑ b₂ : Fin n,
          (∏ b : Fin n, W (c b) (y b)) * ((ind b₁ (y b₁) - p b₁) * (ind b₂ (y b₂) - p b₂))) =
        ∑ b₂ : Fin n, ∑ y : Fin n → Option (Fin Q),
          (∏ b : Fin n, W (c b) (y b)) * ((ind b₁ (y b₁) - p b₁) * (ind b₂ (y b₂) - p b₂)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    exact (Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ hcov b₁ b₂).trans_eq
      (by simp)
  let A : Finset (Fin n → Option (Fin Q)) :=
    Finset.univ.filter fun y : Fin n → Option (Fin Q) ↦
      (2 * q * (n : ℝ)) < (hammingMismatch c y : ℝ)
  have hsum_ind_y : ∀ y : Fin n → Option (Fin Q),
      ∑ b : Fin n, ind b (y b) = (hammingMismatch c y : ℝ) := fun y ↦ by
    rw [hammingMismatch_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [ind]; split_ifs <;> simp
  have hqn_pos : 0 < q * (n : ℝ) := by positivity
  have hA_sq : ∀ y ∈ A, (q * (n : ℝ)) ^ 2 ≤ (∑ b : Fin n, (ind b (y b) - p b)) ^ 2 := by
    intro y hy; rw [Finset.mem_filter] at hy
    have hp_sum : ∑ b : Fin n, p b ≤ q * (n : ℝ) :=
      (Finset.sum_le_sum fun b _ ↦ hW_err (c b)).trans_eq (by simp [mul_comm])
    have hdiff : q * (n : ℝ) < ∑ b : Fin n, (ind b (y b) - p b) := by
      rw [Finset.sum_sub_distrib, hsum_ind_y y]; linarith
    exact sq_le_sq' (by linarith) (le_of_lt hdiff)
  have hprod_nn : ∀ y : Fin n → Option (Fin Q), 0 ≤ ∏ b : Fin n, W (c b) (y b) :=
    fun y ↦ Finset.prod_nonneg fun b _ ↦ hW_nn (c b) (y b)
  have hchain : (q * (n : ℝ)) ^ 2 * ∑ y ∈ A, (∏ b : Fin n, W (c b) (y b)) ≤ (n : ℝ) :=
    calc
      (q * (n : ℝ)) ^ 2 * ∑ y ∈ A, (∏ b : Fin n, W (c b) (y b))
          = ∑ y ∈ A, (∏ b : Fin n, W (c b) (y b)) * (q * (n : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      _ ≤ ∑ y ∈ A, (∏ b : Fin n, W (c b) (y b)) * (∑ b : Fin n, (ind b (y b) - p b)) ^ 2 :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hA_sq y hy) (hprod_nn y)
      _ ≤ ∑ y : Fin n → Option (Fin Q),
            (∏ b : Fin n, W (c b) (y b)) * (∑ b : Fin n, (ind b (y b) - p b)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (hprod_nn y) (sq_nonneg _)
      _ ≤ (n : ℝ) := hvar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ (by positivity)]
  calc
    (∑ y ∈ A, ∏ b : Fin n, W (c b) (y b)) * (q ^ 2 * (n : ℝ))
        = ((q * (n : ℝ)) ^ 2 * ∑ y ∈ A, ∏ b : Fin n, W (c b) (y b)) / (n : ℝ) := by field_simp
    _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hchain hn_pos.le
    _ = 1 := div_self hn_pos.ne'

end ChebyshevMismatch

/-! ### 4. Random Coding with Expurgation (Maximum Error Probability) -/

section RandomCodingExpurgation

private noncomputable def maxLikHammingDec {Q n M' : ℕ} (hM' : 0 < M') (k : ℕ)
    (c : Fin M' → Fin n → Fin Q) (y : Fin n → Option (Fin Q)) : Fin M' :=
  if h : ∃ m : Fin M', hammingMismatch (c m) y ≤ k then Classical.choose h else ⟨0, hM'⟩

private lemma maxLikHammingDec_ne_imp {Q n M' : ℕ} (hM' : 0 < M') (k : ℕ)
    (c : Fin M' → Fin n → Fin Q) (y : Fin n → Option (Fin Q)) (m : Fin M')
    (hne : maxLikHammingDec hM' k c y ≠ m) :
    k < hammingMismatch (c m) y ∨ ∃ m₀ : Fin M', m₀ ≠ m ∧ hammingMismatch (c m₀) y ≤ k := by
  by_cases hm : hammingMismatch (c m) y ≤ k
  · have h : ∃ m₁ : Fin M', hammingMismatch (c m₁) y ≤ k := ⟨m, hm⟩
    have hdec : maxLikHammingDec hM' k c y = Classical.choose h := dite_eq_left h
    rw [hdec] at hne
    exact Or.inr ⟨Classical.choose h, hne, Classical.choose_spec h⟩
  · exact Or.inl (Nat.lt_of_not_le hm)

private lemma sum_codebook_offDiag_le {Q n M' : ℕ} (hQ : 1 ≤ Q) (hM' : 2 ≤ M') (k : ℕ)
    (W : Fin Q → Option (Fin Q) → ℝ) (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_sum : ∀ x, ∑ y : Option (Fin Q), W x y = 1) {m m₀ : Fin M'} (hmm₀ : m₀ ≠ m) :
    ∑ c : Fin M' → Fin n → Fin Q,
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
        (∏ b : Fin n, W (c m b) (y b)) ≤
      ((Q ^ n : ℕ) : ℝ) ^ (M' - 1) * ((2 ^ n * Q ^ k : ℕ) : ℝ) := by
  have hfilter_eq : ∀ c : Fin M' → Fin n → Fin Q,
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
        (∏ b : Fin n, W (c m b) (y b))) =
      ∑ y : Fin n → Option (Fin Q), (∏ b : Fin n, W (c m b) (y b)) *
        (if hammingMismatch (c m₀) y ≤ k then (1 : ℝ) else 0) := fun c ↦ by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  simp_rw [hfilter_eq]
  rw [Finset.sum_comm]
  have hy_bound : ∀ y : Fin n → Option (Fin Q),
      (∑ c : Fin M' → Fin n → Fin Q, (∏ b : Fin n, W (c m b) (y b)) *
        (if hammingMismatch (c m₀) y ≤ k then (1 : ℝ) else 0)) ≤
      (∑ w : Fin n → Fin Q, ∏ b : Fin n, W (w b) (y b)) *
        ((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) := by
    intro y
    let F : Fin M' → (Fin n → Fin Q) → ℝ := fun i w ↦
      if i = m then ∏ b : Fin n, W (w b) (y b)
      else if i = m₀ then (if hammingMismatch w y ≤ k then (1 : ℝ) else 0) else 1
    have hF_nn : ∀ i w, 0 ≤ F i w := fun i w ↦ by
      dsimp [F]; split_ifs <;> [exact Finset.prod_nonneg fun b _ ↦ hW_nn (w b) (y b);
        norm_num; norm_num; norm_num]
    have hm₀' : m₀ ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmm₀, Finset.mem_univ m₀⟩
    have hprod_c : ∀ c : Fin M' → Fin n → Fin Q,
        (∏ b : Fin n, W (c m b) (y b)) *
          (if hammingMismatch (c m₀) y ≤ k then (1 : ℝ) else 0) = ∏ i : Fin M', F i (c i) := by
      intro c
      have hup := prod_update_two_eq (fun _ ↦ (1 : ℝ)) (fun i ↦ F i (c i)) hmm₀.symm
        (∏ b : Fin n, W (c m b) (y b))
        (if hammingMismatch (c m₀) y ≤ k then (1 : ℝ) else 0)
        (by dsimp [F]; rw [ite_eq_left rfl, one_mul])
        (by dsimp [F]; rw [ite_eq_right hmm₀, ite_eq_left rfl, one_mul])
        (fun i h1 h2 ↦ by dsimp [F]; rw [ite_eq_right h1, ite_eq_right h2])
      rw [hup]; simp
    rw [Finset.sum_congr rfl fun c _ ↦ hprod_c c, (Fintype.prod_sum F).symm,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ w : Fin n → Fin Q, F i w)
        (Finset.mem_univ m),
      ← Finset.mul_prod_erase (Finset.univ.erase m) (fun i ↦ ∑ w : Fin n → Fin Q, F i w) hm₀']
    have hsum_m : (∑ w : Fin n → Fin Q, F m w) =
        ∑ w : Fin n → Fin Q, ∏ b : Fin n, W (w b) (y b) :=
      Finset.sum_congr rfl fun w _ ↦ by dsimp [F]; exact ite_eq_left rfl
    have hsum_m₀ : (∑ w : Fin n → Fin Q, F m₀ w) ≤ ((2 ^ n * Q ^ k : ℕ) : ℝ) := by
      have hball : (∑ w : Fin n → Fin Q, F m₀ w) =
          (((Finset.univ : Finset (Fin n → Fin Q)).filter
            fun w ↦ hammingMismatch w y ≤ k).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp [F]; rw [ite_eq_right hmm₀, ite_eq_left rfl]
        split_ifs <;> simp
      exact hball ▸ Nat.cast_le.mpr (card_hammingBall_le hQ y)
    have hsum_rest : (∏ i ∈ (Finset.univ.erase m).erase m₀, ∑ w : Fin n → Fin Q, F i w) =
        ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) := by
      have hconst : ∀ i ∈ (Finset.univ.erase m).erase m₀,
          (∑ w : Fin n → Fin Q, F i w) = ((Q ^ n : ℕ) : ℝ) := fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        simp [F, hi.2.1, hi.1]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have hcard : ((Finset.univ.erase m).erase m₀).card = M' - 2 := by
        rw [Finset.card_erase_of_mem hm₀', Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_fin]; omega
      rw [hcard]
    have hsum_m_nn : 0 ≤ ∑ w : Fin n → Fin Q, F m w := Finset.sum_nonneg fun w _ ↦ hF_nn m w
    have hsum_m₀_nn : 0 ≤ ∑ w : Fin n → Fin Q, F m₀ w := Finset.sum_nonneg fun w _ ↦ hF_nn m₀ w
    rw [hsum_rest]
    calc
      (∑ w : Fin n → Fin Q, F m w) *
          ((∑ w : Fin n → Fin Q, F m₀ w) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2))
          ≤ (∑ w : Fin n → Fin Q, F m w) *
            (((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2)) := by gcongr
      _ = (∑ w : Fin n → Fin Q, ∏ b : Fin n, W (w b) (y b)) *
            ((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) := by rw [hsum_m]; ring
  calc
    ∑ y : Fin n → Option (Fin Q), ∑ c : Fin M' → Fin n → Fin Q,
        (∏ b : Fin n, W (c m b) (y b)) * (if hammingMismatch (c m₀) y ≤ k then (1 : ℝ) else 0)
        ≤ ∑ y : Fin n → Option (Fin Q),
            (∑ w : Fin n → Fin Q, ∏ b : Fin n, W (w b) (y b)) *
              ((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) :=
      Finset.sum_le_sum fun y _ ↦ hy_bound y
    _ = (∑ y : Fin n → Option (Fin Q), ∑ w : Fin n → Fin Q, ∏ b : Fin n, W (w b) (y b)) *
          ((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) := by
      simp_rw [← Finset.sum_mul]
    _ = ((Q ^ n : ℕ) : ℝ) * ((2 ^ n * Q ^ k : ℕ) : ℝ) * ((Q ^ n : ℕ) : ℝ) ^ (M' - 2) := by
      rw [Finset.sum_comm]
      have h1 : ∀ w : Fin n → Fin Q,
          (∑ y : Fin n → Option (Fin Q), ∏ b : Fin n, W (w b) (y b)) = 1 := fun w ↦ by
        rw [(Fintype.prod_sum fun b (z : Option (Fin Q)) ↦ W (w b) z).symm]; simp [hW_sum]
      simp [h1]
    _ = ((Q ^ n : ℕ) : ℝ) ^ (M' - 1) * ((2 ^ n * Q ^ k : ℕ) : ℝ) := by
      rw [show M' - 1 = (M' - 2) + 1 by omega, pow_succ]; ring

private lemma sum_codebook_err_le {Q n M' : ℕ} (hQ : 2 ≤ Q) (hn : 1 ≤ n) (hM' : 2 ≤ M')
    (W : Fin Q → Option (Fin Q) → ℝ) (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_sum : ∀ x, ∑ y : Option (Fin Q), W x y = 1) {q : ℝ} (hq : 0 < q) (hq2 : 2 * q ≤ 1)
    (hW_err : ∀ x, ∑ y ∈ Finset.univ.filter (fun y : Option (Fin Q) ↦ y ≠ some x), W x y ≤ q)
    (m : Fin M') :
    let hpos : 0 < M' := by omega
    let k : ℕ := Nat.floor (2 * q * (n : ℝ))
    (∑ c : Fin M' → Fin n → Fin Q,
      ∑ y ∈ Finset.univ.filter
        (fun y : Fin n → Option (Fin Q) ↦ maxLikHammingDec hpos k c y ≠ m),
        (∏ b : Fin n, W (c m b) (y b))) ≤
      ((Q ^ n : ℕ) : ℝ) ^ M' *
        (1 / (q ^ 2 * (n : ℝ)) +
          (M' : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ))) := by
  intro hpos k
  have hc_err : ∀ c : Fin M' → Fin n → Fin Q,
      (∑ y ∈ Finset.univ.filter
        (fun y : Fin n → Option (Fin Q) ↦ maxLikHammingDec hpos k c y ≠ m),
        (∏ b : Fin n, W (c m b) (y b))) ≤
      1 / (q ^ 2 * (n : ℝ)) +
        ∑ m₀ ∈ Finset.univ.erase m,
          ∑ y ∈ Finset.univ.filter
            (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
            (∏ b : Fin n, W (c m b) (y b)) := by
    intro c
    have hnn : ∀ y : Fin n → Option (Fin Q), 0 ≤ ∏ b : Fin n, W (c m b) (y b) :=
      fun y ↦ Finset.prod_nonneg fun b _ ↦ hW_nn (c m b) (y b)
    have hite_nn : ∀ (P : Prop) [Decidable P] (y : Fin n → Option (Fin Q)),
        0 ≤ if P then ∏ b : Fin n, W (c m b) (y b) else 0 :=
      fun P _ y ↦ by split_ifs <;> [exact hnn y; exact le_rfl]
    have hpt : ∀ y : Fin n → Option (Fin Q),
        (if maxLikHammingDec hpos k c y ≠ m then ∏ b : Fin n, W (c m b) (y b) else 0) ≤
        (if (2 * q * (n : ℝ)) < (hammingMismatch (c m) y : ℝ)
          then ∏ b : Fin n, W (c m b) (y b) else 0) +
          ∑ m₀ ∈ Finset.univ.erase m,
            (if hammingMismatch (c m₀) y ≤ k then ∏ b : Fin n, W (c m b) (y b) else 0) := by
      intro y
      have h1 := hite_nn ((2 * q * (n : ℝ)) < (hammingMismatch (c m) y : ℝ)) y
      have h2 : 0 ≤ ∑ m₀ ∈ Finset.univ.erase m,
          (if hammingMismatch (c m₀) y ≤ k then ∏ b : Fin n, W (c m b) (y b) else 0) :=
        Finset.sum_nonneg fun m₀ _ ↦ hite_nn (hammingMismatch (c m₀) y ≤ k) y
      by_cases hne : maxLikHammingDec hpos k c y ≠ m
      · rw [ite_eq_left hne]
        rcases maxLikHammingDec_ne_imp hpos k c y m hne with hlt | ⟨m₀, hmm₀, hm₀_le⟩
        · rw [ite_eq_left (Nat.lt_of_floor_lt hlt)]; linarith
        · have hle : (∏ b : Fin n, W (c m b) (y b)) ≤ ∑ m₁ ∈ Finset.univ.erase m,
              (if hammingMismatch (c m₁) y ≤ k then ∏ b : Fin n, W (c m b) (y b) else 0) :=
            (Finset.single_le_sum (fun m₁ _ ↦ hite_nn (hammingMismatch (c m₁) y ≤ k) y)
              (Finset.mem_erase.mpr ⟨hmm₀, Finset.mem_univ m₀⟩)).trans_eq'
              (ite_eq_left hm₀_le)
          linarith
      · rw [ite_eq_right hne]; linarith
    have hsum_m₀_eq : (∑ m₀ ∈ Finset.univ.erase m, ∑ y : Fin n → Option (Fin Q),
          if hammingMismatch (c m₀) y ≤ k then ∏ b : Fin n, W (c m b) (y b) else 0) =
        ∑ m₀ ∈ Finset.univ.erase m, ∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
          ∏ b : Fin n, W (c m b) (y b) :=
      Finset.sum_congr rfl fun m₀ _ ↦ (Finset.sum_filter _ _).symm
    calc
      (∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Option (Fin Q) ↦ maxLikHammingDec hpos k c y ≠ m),
          (∏ b : Fin n, W (c m b) (y b)))
          = ∑ y : Fin n → Option (Fin Q),
              (if maxLikHammingDec hpos k c y ≠ m then ∏ b : Fin n, W (c m b) (y b) else 0) :=
        Finset.sum_filter _ _
      _ ≤ ∑ y : Fin n → Option (Fin Q),
            ((if (2 * q * (n : ℝ)) < (hammingMismatch (c m) y : ℝ)
              then ∏ b : Fin n, W (c m b) (y b) else 0) +
              ∑ m₀ ∈ Finset.univ.erase m,
                (if hammingMismatch (c m₀) y ≤ k then ∏ b : Fin n, W (c m b) (y b) else 0)) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
      _ = (∑ y ∈ Finset.univ.filter
            (fun y : Fin n → Option (Fin Q) ↦ (2 * q * (n : ℝ)) < (hammingMismatch (c m) y : ℝ)),
            (∏ b : Fin n, W (c m b) (y b))) +
          ∑ m₀ ∈ Finset.univ.erase m,
            ∑ y ∈ Finset.univ.filter
              (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
              (∏ b : Fin n, W (c m b) (y b)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm, hsum_m₀_eq]
      _ ≤ 1 / (q ^ 2 * (n : ℝ)) +
            ∑ m₀ ∈ Finset.univ.erase m,
              ∑ y ∈ Finset.univ.filter
                (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
                (∏ b : Fin n, W (c m b) (y b)) := by
        gcongr; exact chebyshev_mismatch_prob_le hn W hW_nn hW_sum hq hW_err (c m)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hk_le_n : k ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hratio : ((2 ^ n * Q ^ k : ℕ) : ℝ) / ((Q ^ n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := by
    have hk_le : (k : ℝ) ≤ 2 * q * (n : ℝ) := Nat.floor_le (by positivity)
    have hQn_eq : Q ^ n = Q ^ k * Q ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk_le_n]
    have hQk_pos : (0 : ℝ) < (Q : ℝ) ^ k := by positivity
    have hdiv_eq : ((2 ^ n * Q ^ k : ℕ) : ℝ) / ((Q ^ n : ℕ) : ℝ) =
        (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - k : ℕ) : ℝ)) := by
      rw [hQn_eq]; push_cast; rw [Real.rpow_neg hQ_pos.le, Real.rpow_natCast]; field_simp
    have hexp_le : -((n - k : ℕ) : ℝ) ≤ -(1 - 2 * q) * (n : ℝ) := by
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
      linarith
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Q)) hexp_le)
      (by positivity)
  have hQn_pos : (0 : ℝ) < ((Q ^ n : ℕ) : ℝ) := by positivity
  calc
    (∑ c : Fin M' → Fin n → Fin Q,
      ∑ y ∈ Finset.univ.filter
        (fun y : Fin n → Option (Fin Q) ↦ maxLikHammingDec hpos k c y ≠ m),
        (∏ b : Fin n, W (c m b) (y b)))
        ≤ ∑ c : Fin M' → Fin n → Fin Q,
            (1 / (q ^ 2 * (n : ℝ)) +
              ∑ m₀ ∈ Finset.univ.erase m,
                ∑ y ∈ Finset.univ.filter
                  (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
                  (∏ b : Fin n, W (c m b) (y b))) :=
      Finset.sum_le_sum fun c _ ↦ hc_err c
    _ = ((Q ^ n : ℕ) : ℝ) ^ M' * (1 / (q ^ 2 * (n : ℝ))) +
          ∑ m₀ ∈ Finset.univ.erase m, ∑ c : Fin M' → Fin n → Fin Q,
            ∑ y ∈ Finset.univ.filter
              (fun y : Fin n → Option (Fin Q) ↦ hammingMismatch (c m₀) y ≤ k),
              (∏ b : Fin n, W (c m b) (y b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hcard_c : (Finset.univ : Finset (Fin M' → Fin n → Fin Q)).card = (Q ^ n) ^ M' := by simp
      simp [hcard_c, mul_comm]
    _ ≤ ((Q ^ n : ℕ) : ℝ) ^ M' * (1 / (q ^ 2 * (n : ℝ))) +
          ∑ _m₀ ∈ Finset.univ.erase m,
            ((Q ^ n : ℕ) : ℝ) ^ (M' - 1) * ((2 ^ n * Q ^ k : ℕ) : ℝ) := by
      gcongr with m₀ hm₀
      exact sum_codebook_offDiag_le (by omega) hM' k W hW_nn hW_sum (Finset.mem_erase.mp hm₀).1
    _ ≤ ((Q ^ n : ℕ) : ℝ) ^ M' * (1 / (q ^ 2 * (n : ℝ))) +
          (M' : ℝ) * (((Q ^ n : ℕ) : ℝ) ^ (M' - 1) * ((2 ^ n * Q ^ k : ℕ) : ℝ)) := by
      have hcard_le : ((Finset.univ.erase m).card : ℝ) ≤ (M' : ℝ) :=
        Nat.cast_le.mpr (Finset.card_erase_le.trans (by simp))
      simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = ((Q ^ n : ℕ) : ℝ) ^ M' *
          (1 / (q ^ 2 * (n : ℝ)) + (M' : ℝ) * (((2 ^ n * Q ^ k : ℕ) : ℝ) / ((Q ^ n : ℕ) : ℝ))) := by
      have hpow : ((Q ^ n : ℕ) : ℝ) ^ M' = ((Q ^ n : ℕ) : ℝ) ^ (M' - 1) * ((Q ^ n : ℕ) : ℝ) := by
        conv_lhs => rw [show M' = (M' - 1) + 1 by omega, pow_succ]
      rw [hpow]; field_simp
    _ ≤ ((Q ^ n : ℕ) : ℝ) ^ M' *
          (1 / (q ^ 2 * (n : ℝ)) +
            (M' : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ))) := by
      have h1 : (M' : ℝ) * (((2 ^ n * Q ^ k : ℕ) : ℝ) / ((Q ^ n : ℕ) : ℝ)) ≤
          (M' : ℝ) * ((2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg M')
      have h2 : 1 / (q ^ 2 * (n : ℝ)) + (M' : ℝ) * (((2 ^ n * Q ^ k : ℕ) : ℝ) / ((Q ^ n : ℕ) : ℝ)) ≤
          1 / (q ^ 2 * (n : ℝ)) + (M' : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Random coding with expurgation over a memoryless discrete-erasure channel `W` with
single-letter error probability at most `q`: produces an explicit block code `(enc, dec)` of
size `M` and blocklength `n` achieving a uniform maximum error probability bound across all `M`
messages. -/
theorem exists_maxErr_code_of_singleLetter_err {Q n M : ℕ} (hQ : 2 ≤ Q) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (W : Fin Q → Option (Fin Q) → ℝ) (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_sum : ∀ x, ∑ y : Option (Fin Q), W x y = 1) {q : ℝ} (hq : 0 < q) (hq2 : 2 * q ≤ 1)
    (hW_err : ∀ x, ∑ y ∈ Finset.univ.filter (fun y : Option (Fin Q) ↦ y ≠ some x), W x y ≤ q) :
    ∃ (enc : Fin M → Fin n → Fin Q) (dec : (Fin n → Option (Fin Q)) → Fin M),
      ∀ m : Fin M,
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Option (Fin Q) ↦ dec y ≠ m),
          (∏ b : Fin n, W (enc m b) (y b)) ≤
          2 / (q ^ 2 * (n : ℝ)) +
            4 * (M : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := by
  let M' : ℕ := 2 * M
  have hM'2 : 2 ≤ M' := by omega
  have hM'_pos : 0 < M' := by omega
  let k : ℕ := Nat.floor (2 * q * (n : ℝ))
  let err : (Fin M' → Fin n → Fin Q) → Fin M' → ℝ := fun c m ↦
    ∑ y ∈ Finset.univ.filter
      (fun y : Fin n → Option (Fin Q) ↦ maxLikHammingDec hM'_pos k c y ≠ m),
      (∏ b : Fin n, W (c m b) (y b))
  let B : ℝ := 1 / (q ^ 2 * (n : ℝ)) +
    2 * (M : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ))
  have hm_bound : ∀ m : Fin M',
      (∑ c : Fin M' → Fin n → Fin Q, err c m) ≤ ((Q ^ n : ℕ) : ℝ) ^ M' * B := fun m ↦ by
    have h := sum_codebook_err_le hQ hn hM'2 W hW_nn hW_sum hq hq2 hW_err m
    have hB : 1 / (q ^ 2 * (n : ℝ)) +
        (M' : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) = B := by
      dsimp [M', B]; push_cast; ring
    exact h.trans_eq (by rw [hB])
  have htot : (∑ c : Fin M' → Fin n → Fin Q, ∑ m : Fin M', err c m) ≤
      ((Q ^ n : ℕ) : ℝ) ^ M' * ((M' : ℝ) * B) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun m _ ↦ hm_bound m).trans_eq (by simp [mul_left_comm])
  have hc₀_ex : ∃ c₀ : Fin M' → Fin n → Fin Q, ∑ m : Fin M', err c₀ m ≤ (M' : ℝ) * B := by
    by_contra! hgt
    have hne : (Finset.univ : Finset (Fin M' → Fin n → Fin Q)).Nonempty :=
      ⟨fun _ _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    have hconst : ((Q ^ n : ℕ) : ℝ) ^ M' * ((M' : ℝ) * B) =
        ∑ _c : Fin M' → Fin n → Fin Q, (M' : ℝ) * B := by
      have hcard_c : (Finset.univ : Finset (Fin M' → Fin n → Fin Q)).card = (Q ^ n) ^ M' := by simp
      simp [hcard_c]
    have hlt := hconst ▸ Finset.sum_lt_sum_of_nonempty hne fun c _ ↦ hgt c
    linarith
  rcases hc₀_ex with ⟨c₀, hc₀⟩
  let good : Finset (Fin M') := Finset.univ.filter fun m ↦ err c₀ m ≤ 2 * B
  have herr_nn : ∀ m : Fin M', 0 ≤ err c₀ m := fun m ↦
    Finset.sum_nonneg fun y _ ↦ Finset.prod_nonneg fun b _ ↦ hW_nn (c₀ m b) (y b)
  have hB_pos : 0 < B := by
    have h1 : 0 < 1 / (q ^ 2 * (n : ℝ)) := by positivity
    have h2 : 0 ≤ 2 * (M : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := by
      positivity
    linarith
  have hgood : M ≤ good.card := by
    by_contra! hlt
    let bad : Finset (Fin M') := Finset.univ \ good
    have hbad_card : M < bad.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
    have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by omega)
    have hbad_lt : ∀ m ∈ bad, 2 * B < err c₀ m := fun m hm ↦ by
      by_contra! hle
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hle⟩)
    have hlt1 : 2 * (M : ℝ) * B < ∑ m ∈ bad, err c₀ m := by
      calc
        2 * (M : ℝ) * B < 2 * (bad.card : ℝ) * B := by
          have hM_lt : (M : ℝ) < (bad.card : ℝ) := Nat.cast_lt.mpr hbad_card
          nlinarith
        _ = ∑ _m ∈ bad, 2 * B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ m ∈ bad, err c₀ m := Finset.sum_lt_sum_of_nonempty hbad_ne hbad_lt
    have hle2 : ∑ m ∈ bad, err c₀ m ≤ (M' : ℝ) * B :=
      (Finset.sum_le_univ_sum_of_nonneg herr_nn).trans hc₀
    have hM'B : (M' : ℝ) * B = 2 * (M : ℝ) * B := by dsimp [M']; push_cast; ring
    linarith
  let ι : Fin M → Fin M' := fun m ↦ (good.equivFin.symm (Fin.castLE hgood m)).1
  have hι_mem : ∀ m : Fin M, ι m ∈ good := fun m ↦ (good.equivFin.symm (Fin.castLE hgood m)).2
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp (good.equivFin.symm.injective.comp (Fin.castLE_injective hgood))
  let inv : Fin M' → Fin M := fun m' ↦
    if h : ∃ m : Fin M, ι m = m' then Classical.choose h else ⟨0, hM⟩
  have hinv : ∀ m : Fin M, inv (ι m) = m := fun m ↦ by
    have h : ∃ m₁ : Fin M, ι m₁ = ι m := ⟨m, rfl⟩
    have hdef : inv (ι m) = Classical.choose h := dite_eq_left h
    exact hι_inj (hdef ▸ Classical.choose_spec h)
  refine ⟨fun m ↦ c₀ (ι m), fun y ↦ inv (maxLikHammingDec hM'_pos k c₀ y), fun m ↦ ?_⟩
  have hsub : (Finset.univ.filter fun y : Fin n → Option (Fin Q) ↦
      inv (maxLikHammingDec hM'_pos k c₀ y) ≠ m) ⊆
      Finset.univ.filter fun y : Fin n → Option (Fin Q) ↦
        maxLikHammingDec hM'_pos k c₀ y ≠ ι m := by
    intro y hy; rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, fun heq ↦ hy.2 (by rw [heq, hinv m])⟩
  have herr_ι : err c₀ (ι m) ≤ 2 * B := (Finset.mem_filter.mp (hι_mem m)).2
  have h2B : 2 * B = 2 / (q ^ 2 * (n : ℝ)) +
      4 * (M : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := by dsimp [B]; ring
  calc
    (∑ y ∈ Finset.univ.filter
        (fun y : Fin n → Option (Fin Q) ↦ inv (maxLikHammingDec hM'_pos k c₀ y) ≠ m),
        (∏ b : Fin n, W (c₀ (ι m) b) (y b)))
        ≤ err c₀ (ι m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
        Finset.prod_nonneg fun b _ ↦ hW_nn (c₀ (ι m) b) (y b)
    _ ≤ 2 * B := herr_ι
    _ = 2 / (q ^ 2 * (n : ℝ)) +
          4 * (M : ℝ) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * q) * (n : ℝ)) := h2B

end RandomCodingExpurgation

end Papers.arxiv_2402_02189
