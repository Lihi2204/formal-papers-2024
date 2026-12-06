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

public import Papers.arxiv_2405_11148.FiniteDimNorming
public import Papers.arxiv_2405_11148.TupleQuotients

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 4 (Part 2b): Quotient Dual Norms, `aVec`, and Orbit-Closure Invariance

Formalizes `\label{l:norms_on_quotient}`, and
`\label{l:invariance}` from Section 4 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`.

## Main declarations

- `quotient_norm_eq_sup_of_sep`, `quotient_norm_eq_sup_zStar`, `norm_linearComb_of_sup_zeta`
- `aVec`, `aVec_def`, `aVec_mem_Icc`
- `norm_linearComb_evalRenormed_eq_dot_aVec`, `norm_linearComb_evalRenormed_eq_dot_aVec_Icc`,
  `aVec_zero_eq_iff_orbitClosure_of_almostEquiv`, `aVec_eq_iff_orbitClosure_of_almostEquiv`,
  `aVec_eq_iff_orbitClosure_length_two`, `norm_linearComb_evalRenormed_eq_dot_aVec_of_orbitClosure`

## Source correspondence

- `\label{l:norms_on_quotient}` (`arXiv:2405.11148v1`, Sec. 4, L1291–1428):
  `quotient_norm_eq_sup_zStar`.
- `\label{c:norms on the dual}` (`arXiv:2405.11148v1`, Sec. 4, L1436–1462): `aVec`,
  `norm_linearComb_evalRenormed_eq_dot_aVec`, `aVec_eq_iff_orbitClosure_of_almostEquiv`,
  `aVec_eq_iff_orbitClosure_length_two`.
- `\label{l:invariance}` (`arXiv:2405.11148v1`, Sec. 4, L1468–1490):
  `norm_linearComb_evalRenormed_eq_dot_aVec_of_orbitClosure`.

## Formalization Notes

- In `\label{c:norms on the dual}` (`arXiv:2405.11148v1`, L1442), `a(t) = a(s) ↔ [t] = [s]`
  holds unconditionally for `n = 1` and for `n ≥ 1` under `IsAlmostEquiv G t s`, whereas for
  `n ≥ 2` without almost-equivalence, row `0` can match for distinct pairs
  `(b(t|_0^1), b(t|_0^2))` under `\label{l:bmap}` weights.
-/

public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty

/-! ### 1. Quotient norm, `aVec`,
and invariance -/

section QuotientUpperBound

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

private lemma exists_nat_tail_lt {L : ℝ} (h9L : 9 < L) {lam : ℕ → ℝ}
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (m₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, m₀ < M ∧ lam M + L ^ (-1 - 3 * (M : ℤ)) < 1 + ε := by
  have h1L : 1 < L := lt_trans (by norm_num) h9L; have hL0 : 0 < L := zero_lt_one.trans h1L
  have hr_lt : L ^ (-3 : ℤ) < 1 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1L (by omega))
  have hzpow : ∀ M : ℕ, L ^ (-1 - 3 * (M : ℤ)) = L⁻¹ * (L ^ (-3 : ℤ)) ^ M := fun M ↦ by
    rw [show (-1 - 3 * (M : ℤ) : ℤ) = (-1 : ℤ) + (-3 : ℤ) * (M : ℤ) by ring,
      zpow_add₀ hL0.ne', zpow_neg_one, zpow_mul, zpow_natCast]
  have htend : Tendsto (fun M : ℕ ↦ lam M + L ^ (-1 - 3 * (M : ℤ))) atTop (𝓝 1) := by
    simp_rw [hzpow]; simpa only [add_zero, mul_zero] using hlam_tend.add
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_nonneg hL0.le _) hr_lt))
  obtain ⟨M₁, hM₁⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  exact ⟨max M₁ (m₀ + 1), by omega, hM₁ _ (le_max_left _ _)⟩

private lemma sum_range_zpow_inv_lt {L : ℝ} (h9L : 9 < L) (K : ℕ) :
    ∑ d ∈ Finset.range K, L ^ (-((d + 1 : ℕ) : ℤ)) < 1 / 8 := by
  have hr_pos : 0 < L⁻¹ := inv_pos.mpr (lt_trans (by norm_num) h9L)
  have hr_lt : L⁻¹ < 1 / 9 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) h9L
  simp_rw [fun d : ℕ ↦ show L ^ (-((d + 1 : ℕ) : ℤ)) = L⁻¹ * (L⁻¹) ^ d by
    rw [zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, inv_pow, mul_comm], ← Finset.mul_sum]
  have hle : ∑ d ∈ Finset.range K, (L⁻¹) ^ d ≤ (1 - L⁻¹)⁻¹ :=
    ((summable_geometric_of_lt_one hr_pos.le (hr_lt.trans (by norm_num))).sum_le_tsum
      (Finset.range K) fun _ _ ↦ pow_nonneg hr_pos.le _).trans_eq
      (tsum_geometric_of_lt_one hr_pos.le (hr_lt.trans (by norm_num)))
  have hinv : (1 - L⁻¹)⁻¹ < 9 / 8 := by
    simpa using (inv_lt_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 8 / 9)).mpr (by linarith)
  calc L⁻¹ * ∑ d ∈ Finset.range K, (L⁻¹) ^ d ≤ L⁻¹ * (1 - L⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left hle hr_pos.le
    _ < (1 / 9) * (9 / 8) := mul_lt_mul' hr_lt.le hinv (inv_nonneg.mpr (by linarith)) (by norm_num)
    _ = 1 / 8 := by norm_num

section UpperComb

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
  (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)

include hcomb

private lemma sum_inv_b_tail_lt {p q : ℕ} {s : Fin (q + 1) → X} (hs : IsNTuple G' t₀ p q s)
    (M : ℕ) (S : Finset (Fin q)) (hS : ∀ k ∈ S, M + 1 ≤ p + k.succ.1) :
    ∑ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ <
      L ^ (-1 - 3 * (M : ℤ)) := by
  have hL0 : 0 < L := hcomb.pos_L; let r : ℝ := L ^ (-3 : ℤ)
  have hr_nn : 0 ≤ r := zpow_nonneg hL0.le _
  have hr_lt_half : r < 1 / 2 := by
    have hL3 : (2 : ℝ) < L ^ (3 : ℕ) := by have h9 := hcomb.nine_lt_L; rw [pow_three]; nlinarith
    rw [show r = (L ^ (3 : ℕ))⁻¹ by
      dsimp only [r]; rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast], one_div]
    exact (inv_lt_inv₀ (pow_pos hL0 3) (by norm_num)).mpr hL3
  let φ : Fin q → ℕ := fun k ↦ p + k.succ.1 - (M + 1)
  have hφ_inj : Set.InjOn φ S := fun k₁ h1 k₂ h2 heq ↦ Fin.ext (by
    have := hS k₁ h1; have := hS k₂ h2; dsimp only [φ] at heq; simp only [Fin.val_succ] at *; omega)
  have hterm : ∀ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ ≤
      L ^ (-2 - 3 * (M : ℤ)) * r ^ (φ k) := fun k hk ↦ by
    have hk_ge := hS k hk
    have hb_lb := hcomb.pow_le_b (hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))
    have hexp : -(3 * ((p + k.succ.1 : ℕ) : ℤ) - 1) =
        (-2 - 3 * (M : ℤ)) + (-3 : ℤ) * ((φ k : ℕ) : ℤ) := by dsimp only [φ]; omega
    calc (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹
        ≤ L ^ (-(3 * ((p + k.succ.1 : ℕ) : ℤ) - 1)) := by
          rw [zpow_neg]; exact inv_anti₀ (zpow_pos hL0 _) hb_lb
      _ = L ^ (-2 - 3 * (M : ℤ)) * r ^ (φ k) := by
          rw [hexp, zpow_add₀ hL0.ne', zpow_mul, zpow_natCast]
  have hsum_lt_L : ∑ d ∈ S.image φ, r ^ d < L := by
    have hle := ((summable_geometric_of_lt_one hr_nn (hr_lt_half.trans (by norm_num))).sum_le_tsum
      (S.image φ) fun _ _ ↦ pow_nonneg hr_nn _).trans_eq
      (tsum_geometric_of_lt_one hr_nn (hr_lt_half.trans (by norm_num)))
    have hinv2 : (1 - r)⁻¹ < 2 := by
      simpa using (inv_lt_inv₀ (by linarith) (by norm_num)).mpr (by linarith : (1 / 2 : ℝ) < 1 - r)
    linarith [hcomb.nine_lt_L]
  calc ∑ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹
      ≤ ∑ k ∈ S, L ^ (-2 - 3 * (M : ℤ)) * r ^ (φ k) := Finset.sum_le_sum hterm
    _ = L ^ (-2 - 3 * (M : ℤ)) * ∑ d ∈ S.image φ, r ^ d := by
        rw [← Finset.mul_sum, Finset.sum_image hφ_inj]
    _ < L ^ (-2 - 3 * (M : ℤ)) * L := mul_lt_mul_of_pos_left hsum_lt_L (zpow_pos hL0 _)
    _ = L ^ (-1 - 3 * (M : ℤ)) := by rw [← zpow_add_one₀ hL0.ne']; congr 1; ring

private lemma sum_rho_tail_lt_eighth {p q : ℕ} {s' : Fin (q + 1) → X} (hs' : IsNTuple G' t₀ p q s')
    {x : C₀(X, ℝ)} (hx : ∀ z, |x z| ≤ 1) (S : Finset (Fin q)) :
    ∑ r ∈ S, |x (s' r.succ)| /
        b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) < 1 / 8 := by
  have hterm : ∀ r ∈ S, |x (s' r.succ)| /
        b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) ≤
      L ^ (-((r.1 + 1 : ℕ) : ℤ)) := fun r _ ↦ by
    have hslice := hs'.slice (Nat.succ_pos r.1) (Fin.is_le r.succ)
    have hpow := (zpow_le_zpow_right₀ hcomb.one_le_L (by simp only [Fin.val_succ]; omega :
      ((r.1 + 1 : ℕ) : ℤ) ≤ 3 * ((p + r.succ.1 : ℕ) : ℤ) - 1)).trans (hcomb.pow_le_b hslice)
    rw [div_eq_mul_inv]
    exact (mul_le_mul (hx _) (by rw [zpow_neg]; exact inv_anti₀ (zpow_pos hcomb.pos_L _) hpow)
      (inv_nonneg.mpr (hcomb.b_pos hslice).le) zero_le_one).trans_eq (one_mul _)
  exact (Finset.sum_le_sum hterm).trans_lt ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ ↦ zpow_nonneg hcomb.pos_L.le _).trans_lt
    ((Fin.sum_univ_eq_sum_range (fun d ↦ L ^ (-((d + 1 : ℕ) : ℤ))) q).symm ▸
      sum_range_zpow_inv_lt hcomb.nine_lt_L q))

private lemma b_pow_mul_le_of_extend {p q j r : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) (hrq : r ≤ q)
    {s' : Fin (q + 1) → X} (hs' : IsNTuple G' t₀ p q s')
    {u : Fin (j + 1) → X} (hu : IsNTuple G' t₀ p j u) :
    L ^ (r - j) * b p u ≤ b p (tupleSlice s' 0 r (Nat.zero_le r) hrq) := by
  induction r, hjr using Nat.le_induction with
  | base =>
    change L ^ (j + 1 - j) * b p u ≤ _; rw [Nat.add_sub_cancel_left, pow_one]
    have hmul : L * b p u ≤ L ^ ((c p j : ℤ) + 1) :=
      (mul_le_mul_of_nonneg_left (hcomb.b_le_pow hu) hcomb.pos_L.le).trans_eq
        (by rw [← zpow_natCast, zpow_add_one₀ hcomb.pos_L.ne', mul_comm])
    exact (hmul.trans (zpow_le_zpow_right₀ hcomb.one_le_L (by omega :
      (c p j : ℤ) + 1 ≤ (c p j : ℤ) + 2))).trans (by
      simpa using hcomb.pow_add_two_le_extend hj1 (hs'.slice (by omega : 0 < j + 1) hrq))
  | succ m hm ih =>
    have hslice_eq : tupleSlice (tupleSlice s' 0 (m + 1) (Nat.zero_le _) hrq)
        0 m (Nat.zero_le m) (Nat.le_succ m) = tupleSlice s' 0 m (Nat.zero_le m) (by omega) := by
      ext k; simp
    rw [show m + 1 - j = m - j + 1 by omega, pow_succ', mul_assoc]
    exact ((mul_le_mul_of_nonneg_left (ih (by omega)) hcomb.pos_L.le).trans_lt (by
      simpa [hslice_eq] using hcomb.mul_lt_extend (by omega : 1 ≤ m)
        (hs'.slice (by omega : 0 < m + 1) hrq))).le

private lemma sum_extend_tail_lt {p q j : ℕ} (hj1 : 1 ≤ j) {s' : Fin (q + 1) → X}
    (hs' : IsNTuple G' t₀ p q s') {u : Fin (j + 1) → X} (hu : IsNTuple G' t₀ p j u)
    {x : C₀(X, ℝ)} (hx : ∀ z, |x z| ≤ 1) (S : Finset (Fin q)) (hS : ∀ r ∈ S, j < r.succ.1) :
    ∑ r ∈ S, |x (s' r.succ)| /
        b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) ≤
      (b p u)⁻¹ * (1 / 8) := by
  let ψ : Fin q → ℕ := fun r ↦ r.succ.1 - j - 1
  have hψ_inj : Set.InjOn ψ S := fun r₁ h1 r₂ h2 heq ↦ Fin.ext (by
    have := hS r₁ h1; have := hS r₂ h2; dsimp only [ψ] at heq; simp only [Fin.val_succ] at *; omega)
  have hbu_pos : 0 < b p u := hcomb.b_pos hu
  have hterm : ∀ r ∈ S, |x (s' r.succ)| /
        b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) ≤
      (b p u)⁻¹ * L ^ (-((ψ r + 1 : ℕ) : ℤ)) := fun r hr ↦ by
    have hinv : (b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)))⁻¹ ≤
        (b p u)⁻¹ * L ^ (-((ψ r + 1 : ℕ) : ℤ)) :=
      (inv_anti₀ (mul_pos (pow_pos hcomb.pos_L _) hbu_pos)
        (b_pow_mul_le_of_extend hcomb hj1 (hS r hr) (Fin.is_le r.succ) hs' hu)).trans_eq (by
          rw [mul_inv_rev, show r.succ.1 - j = ψ r + 1 by have := hS r hr; dsimp only [ψ]; omega,
            zpow_neg, zpow_natCast])
    rw [div_eq_mul_inv]
    exact (mul_le_mul (hx _) hinv (inv_nonneg.mpr (hcomb.b_pos
      (hs'.slice (Nat.succ_pos r.1) (Fin.is_le r.succ))).le) zero_le_one).trans_eq (one_mul _)
  have hsub : S.image ψ ⊆ Finset.range q := fun d hd ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd; have := r.isLt; have := hS r hr
    exact Finset.mem_range.mpr (by dsimp only [ψ]; simp only [Fin.val_succ] at *; omega)
  have hsum_zpow : ∑ d ∈ S.image ψ, L ^ (-((d + 1 : ℕ) : ℤ)) < 1 / 8 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      zpow_nonneg hcomb.pos_L.le _).trans_lt (sum_range_zpow_inv_lt hcomb.nine_lt_L q)
  exact (Finset.sum_le_sum hterm).trans ((by rw [← Finset.mul_sum, Finset.sum_image hψ_inj] :
    ∑ r ∈ S, (b p u)⁻¹ * L ^ (-((ψ r + 1 : ℕ) : ℤ)) =
      (b p u)⁻¹ * ∑ d ∈ S.image ψ, L ^ (-((d + 1 : ℕ) : ℤ))).trans_le
    (mul_le_mul_of_nonneg_left hsum_zpow.le (inv_nonneg.mpr hbu_pos.le)))

private lemma norm_quotient_main_case_le (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_ge : ∀ m, 1 ≤ lam m)
    {i n p q : ℕ} (hip : i ≤ p) (hp_lt : p < i + n) {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) {s' : Fin (q + 1) → X} (hs' : IsNTuple G' t₀ p q s')
    (hs'_pt : ∀ r : Fin (q + 1), s' r ∈ ptOrbitClosure G (t₀ (p + r.1)))
    (ζ : Fin (n + 1) → Fin (n + 1) → ℝ) (hζ_pos : 0 < ζ 0 (Fin.last n))
    (hζ_nn : ∀ {j k : Fin (n + 1)}, j < k → 0 ≤ ζ j k)
    (hζ_tail : ∀ {j k : Fin (n + 1)} (hjk : j < k), (j, k) ≠ (0, Fin.last n) →
      ζ j k = (b (i + j.1) (tupleSlice t j.1 k.1 hjk.le (Fin.is_le k)))⁻¹)
    {v : Fin (n + 1) → ℝ} (hv : ∀ k, 4 / 5 ≤ v k ∧ v k ≤ 1) (zVal : Fin (n + 1) → ℝ) (A : ℝ)
    (hzVal_eq : ∀ k, zVal k = lam (i + k.1) * v k + ∑ j ∈ Finset.univ.filter (k < ·), ζ k j * v j)
    (hzVal_le_A : ∀ k, zVal k ≤ A) (h1_le_A : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) {x : C₀(X, ℝ)}
    (hx_abs : ∀ z, |x z| ≤ 1)
    (hx_pt_le : ∀ (k : Fin (n + 1)) {z : X}, z ∈ ptOrbitClosure G (t₀ (i + k.1)) → |x z| ≤ v k)
    (havoid : ∀ {d : ℕ}, 1 ≤ d → ∀ (hdq : d ≤ q) (hpd : p + d ≤ i + n),
      (if p = i ∧ d = n then
        b p (tupleSlice s' 0 d (Nat.zero_le _) hdq) < (ζ 0 (Fin.last n))⁻¹ / (1 + ε)
       else b p (tupleSlice s' 0 d (Nat.zero_le _) hdq) <
        b p (tupleSlice t (p - i) (p - i + d) (Nat.le_add_right _ _) (by omega))) →
      ∃ j : Fin (d + 1), x (s' ⟨j.1, by omega⟩) = 0) :
    lam p * |x (s' 0)| + ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ p + r.succ.1 ≤ i + n),
        |x (s' r.succ)| / b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) ≤
      (1 + ε) * A := by
  classical
  let k₀ : Fin (n + 1) := ⟨p - i, by omega⟩
  let Smain : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ p + r.succ.1 ≤ i + n
  let term : Fin q → ℝ := fun r ↦
    |x (s' r.succ)| / b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ))
  let idxFn : Fin q → Fin (n + 1) :=
    fun r ↦ ⟨min n (p - i + r.succ.1), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hidx_val : ∀ r ∈ Smain, (idxFn r).1 = p - i + r.succ.1 := fun r hr ↦
    min_eq_right (by have := (Finset.mem_filter.mp hr).2; omega)
  have hidx_gt : ∀ r ∈ Smain, k₀ < idxFn r := fun r hr ↦ by
    rw [Fin.lt_def, hidx_val r hr]; dsimp [k₀]; have := Fin.succ_pos r; omega
  have hidx_inj : Set.InjOn idxFn Smain := fun r₁ h1 r₂ h2 heq ↦ Fin.ext (by
    have := hidx_val r₁ h1; have := hidx_val r₂ h2; have := congrArg Fin.val heq
    simp only [Fin.val_succ] at *; omega)
  have hζ_term : ∀ {d : ℕ}, 1 ≤ d → ∀ (hpd : p + d ≤ i + n), ¬ (p = i ∧ d = n) →
      (b p (tupleSlice t (p - i) (p - i + d) (Nat.le_add_right _ _) (by omega)))⁻¹ =
        ζ k₀ ⟨p - i + d, by omega⟩ := fun {d} hd hpd hne ↦ by
    have hne_p : (k₀, (⟨p - i + d, by omega⟩ : Fin (n + 1))) ≠ (0, Fin.last n) := fun hp ↦ by
      have h1 := congrArg Fin.val (Prod.mk.inj hp).1; dsimp [k₀] at h1
      have h2 := congrArg Fin.val (Prod.mk.inj hp).2; simp at h2
      exact hne ⟨by omega, by omega⟩
    have h := hζ_tail (show k₀ < ⟨p - i + d, by omega⟩ by change p - i < p - i + d; omega) hne_p
    exact (congrArg (fun a ↦ (b a (tupleSlice t k₀.1 (p - i + d) (by dsimp [k₀]; omega)
      (by omega)))⁻¹) (by dsimp [k₀]; omega : i + k₀.1 = p)).symm.trans h.symm
  have hsub_sum : ∀ S : Finset (Fin (n + 1)), S ⊆ Finset.univ.filter (k₀ < ·) →
      ∑ k ∈ S, ζ k₀ k * v k ≤ ∑ k ∈ Finset.univ.filter (k₀ < ·), ζ k₀ k * v k := fun S hS ↦
    Finset.sum_le_sum_of_subset_of_nonneg hS fun k hk _ ↦
      mul_nonneg (hζ_nn (Finset.mem_filter.mp hk).2) (by linarith [(hv k).1])
  have hsum_img : ∀ (S : Finset (Fin q)), S ⊆ Smain → ∀ c : ℝ,
      (∀ r ∈ S, term r ≤ c * (ζ k₀ (idxFn r) * v (idxFn r))) →
      ∑ r ∈ S, term r ≤ c * ∑ j ∈ S.image idxFn, ζ k₀ j * v j := fun S hS c hterm ↦
    (Finset.sum_le_sum hterm).trans_eq
      ((Finset.mul_sum _ _ _).symm.trans (by rw [Finset.sum_image (hidx_inj.mono hS)]))
  have hxr_le : ∀ r ∈ Smain, |x (s' r.succ)| ≤ v (idxFn r) := fun r hr ↦ hx_pt_le (idxFn r) (by
    simpa [show i + (idxFn r).1 = p + r.succ.1 by rw [hidx_val r hr]; omega] using hs'_pt r.succ)
  have hx0_term : lam p * |x (s' 0)| ≤ lam (i + k₀.1) * v k₀ := by
    have hpeq : p = i + k₀.1 := by dsimp [k₀]; omega
    exact hpeq ▸ mul_le_mul_of_nonneg_left
      (hx_pt_le k₀ (by simpa [← hpeq] using hs'_pt 0)) (hlam_nn _)
  have hgood_term : ∀ r (hr : r ∈ Smain), ¬ (p = i ∧ r.succ.1 = n) →
      b p (tupleSlice t (p - i) (p - i + r.succ.1) (Nat.le_add_right _ _)
        (by have := (Finset.mem_filter.mp hr).2; omega)) ≤
        b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) →
      term r ≤ ζ k₀ (idxFn r) * v (idxFn r) := fun r hr hne hbd ↦ by
    have hpd := (Finset.mem_filter.mp hr).2
    have hbinv : (b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)))⁻¹ ≤
        ζ k₀ (idxFn r) := by
      rw [show idxFn r = ⟨p - i + r.succ.1, by omega⟩ from Fin.ext (hidx_val r hr),
        ← hζ_term (d := r.succ.1) (Nat.succ_le_of_lt (Fin.succ_pos r)) hpd hne]
      obtain ⟨hu_r, hbu_r⟩ :=
        shiftedSlice_isNTuple b ht hip (Nat.succ_le_of_lt (Fin.succ_pos r)) hpd
      exact inv_anti₀ (hbu_r ▸ hcomb.b_pos hu_r) hbd
    dsimp only [term]; rw [div_eq_mul_inv, mul_comm (ζ k₀ (idxFn r)) (v (idxFn r))]
    exact mul_le_mul (hxr_le r hr) hbinv (inv_nonneg.mpr (hcomb.b_pos
      (hs'.slice (Nat.succ_pos r.1) (Fin.is_le r.succ))).le) (by linarith [(hv (idxFn r)).1])
  let m := min q (i + n - p)
  let Bad : ℕ → Prop := fun d ↦ ∃ (_ : 1 ≤ d) (hdm : d ≤ m),
    if p = i ∧ d = n then
      b p (tupleSlice s' 0 d (Nat.zero_le _) (hdm.trans (min_le_left _ _))) <
        (ζ 0 (Fin.last n))⁻¹ / (1 + ε)
    else b p (tupleSlice s' 0 d (Nat.zero_le _) (hdm.trans (min_le_left _ _))) <
      b p (tupleSlice t (p - i) (p - i + d) (Nat.le_add_right _ _) (by omega))
  have hA := hzVal_le_A k₀; rw [hzVal_eq k₀] at hA
  by_cases hbad : ∃ d, Bad d
  · refine le_trans ?_ (by nlinarith : A ≤ (1 + ε) * A)
    let d₀ := Nat.find hbad; obtain ⟨hd1, hdm, hbad_d0⟩ := Nat.find_spec hbad
    have hgood_lt : ∀ r ∈ Smain, r.succ.1 < d₀ → term r ≤ ζ k₀ (idxFn r) * v (idxFn r) :=
      fun r hr hrd0 ↦ by
        have hne_pin : ¬ (p = i ∧ r.succ.1 = n) := fun ⟨_, hrn⟩ ↦ by
          have := (hdm.trans (min_le_right _ _)).trans (by omega : i + n - p ≤ n); omega
        refine hgood_term r hr hne_pin ?_
        by_contra hlt; push Not at hlt
        exact Nat.find_min hbad hrd0
          ⟨Nat.succ_pos _, le_min (Nat.lt_succ_iff.mp r.succ.isLt) (by omega),
            by simpa only [hne_pin, ↓reduceIte] using hlt⟩
    obtain ⟨j, hj0_x⟩ := havoid hd1 (hdm.trans (min_le_left _ _))
      (by have := hdm.trans (min_le_right _ _); omega) hbad_d0
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · let Slt := Smain.filter fun r : Fin q ↦ r.succ.1 < d₀
      let Sge := Smain.filter fun r : Fin q ↦ d₀ ≤ r.succ.1
      have hSlt_le : ∑ r ∈ Slt, term r ≤ ∑ k ∈ Finset.univ.filter (k₀ < ·), ζ k₀ k * v k := by
        have h1 := hsum_img Slt (Finset.filter_subset _ _) 1 fun r hr ↦ by
          rw [one_mul]; exact hgood_lt r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
        rw [one_mul] at h1; exact h1.trans (hsub_sum _ fun k hk ↦ by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_gt r (Finset.mem_filter.mp hr).1⟩)
      have hSge_lt := sum_rho_tail_lt_eighth hcomb hs' hx_abs Sge
      have hpart : ∑ r ∈ Smain, term r = ∑ r ∈ Slt, term r + ∑ r ∈ Sge, term r := by
        rw [← Finset.sum_filter_add_sum_filter_not Smain (fun r : Fin q ↦ r.succ.1 < d₀),
          show Smain.filter (fun r : Fin q ↦ ¬ r.succ.1 < d₀) = Sge by ext r; simp [Sge]]
      have hlam_v : (4 / 5 : ℝ) ≤ lam (i + k₀.1) * v k₀ := by
        nlinarith [hlam_ge (i + k₀.1), (hv k₀).1]
      rw [show x (s' 0) = 0 by simpa [hj0] using hj0_x, abs_zero, mul_zero, zero_add, hpart]
      linarith
    · have hj_le_d0 : j.1 ≤ d₀ := Nat.lt_succ_iff.mp j.isLt
      have hj_lt_m : j.1 ≤ m := hj_le_d0.trans hdm
      let r_j : Fin q := ⟨j.1 - 1, by have := hj_lt_m.trans (min_le_left _ _); omega⟩
      have hxrj : x (s' r_j.succ) = 0 :=
        (congrArg (fun a : Fin (q + 1) ↦ x (s' a)) (Fin.ext (by simp [r_j]; omega))).trans hj0_x
      have hS_erase : ∑ r ∈ Smain, term r = ∑ r ∈ Smain.erase r_j, term r :=
        (Finset.sum_subset (Finset.erase_subset _ _) fun r _ hnot ↦ by
          obtain rfl : r = r_j := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, ‹_›⟩)
          simp [term, hxrj]).symm
      by_cases hpin_j : p = i ∧ j.1 = n
      · have h1 := hsum_img (Smain.erase r_j) (Finset.erase_subset _ _) 1 fun r hr ↦ by
          rw [one_mul]; refine hgood_lt r (Finset.mem_of_mem_erase hr) ?_
          have hpd := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
          have hd0n : d₀ = n :=
            le_antisymm ((hdm.trans (min_le_right _ _)).trans (by omega)) (hpin_j.2 ▸ hj_le_d0)
          have hr_val : r.succ.1 ≠ j.1 := fun heq ↦ Finset.ne_of_mem_erase hr
            (Fin.ext (by simp [r_j]; simp only [Fin.val_succ] at heq; omega))
          omega
        rw [one_mul] at h1
        have hsum_le := hS_erase ▸ h1.trans (hsub_sum _ fun k hk ↦ by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_gt r (Finset.mem_of_mem_erase hr)⟩)
        linarith
      · have hpj : p + j.1 ≤ i + n := by have := hj_lt_m.trans (min_le_right _ _); omega
        let idx_j : Fin (n + 1) := ⟨p - i + j.1, by omega⟩
        have hidx_j_gt : k₀ < idx_j := by change p - i < p - i + j.1; omega
        let u_j : Fin (j.1 + 1) → X := fun r ↦ t ⟨p - i + r.1, by omega⟩
        obtain ⟨hu_j, hbu_j⟩ := shiftedSlice_isNTuple b ht hip hj_pos hpj
        let Slt := (Smain.erase r_j).filter fun r : Fin q ↦ r.succ.1 < j.1
        let Sgt := (Smain.erase r_j).filter fun r : Fin q ↦ ¬ r.succ.1 < j.1
        have hSlt_le : ∑ r ∈ Slt, term r ≤ ∑ k ∈ Slt.image idxFn, ζ k₀ k * v k := by
          have h1 := hsum_img Slt ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) 1
            fun r hr ↦ by
              rw [one_mul]; exact hgood_lt r (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
                ((Finset.mem_filter.mp hr).2.trans_le hj_le_d0)
          rwa [one_mul] at h1
        have hSgt_le : ∑ r ∈ Sgt, term r ≤ ζ k₀ idx_j * v idx_j :=
          (sum_extend_tail_lt hcomb hj_pos hs' hu_j hx_abs Sgt fun r hr ↦ by
            obtain ⟨hr_er, _⟩ := Finset.mem_filter.mp hr
            have hne : r.succ.1 ≠ j.1 := fun heq ↦ Finset.ne_of_mem_erase hr_er
              (Fin.ext (by simp [r_j]; simp only [Fin.val_succ] at heq; omega))
            omega).trans (by
              rw [← show ζ k₀ idx_j = (b p u_j)⁻¹ by rw [← hζ_term hj_pos hpj hpin_j, hbu_j]]
              exact mul_le_mul_of_nonneg_left (by linarith [(hv idx_j).1]) (hζ_nn hidx_j_gt))
        have hsum_ins : ∑ k ∈ Slt.image idxFn, ζ k₀ k * v k + ζ k₀ idx_j * v idx_j ≤
            ∑ k ∈ Finset.univ.filter (k₀ < ·), ζ k₀ k * v k := by
          rw [← Finset.add_sum_erase _ (fun k ↦ ζ k₀ k * v k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_j_gt⟩)]
          have hsub : Slt.image idxFn ⊆ (Finset.univ.filter (k₀ < ·)).erase idx_j := fun k hk ↦ by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨hr_er, hr_lt⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hr_lt.ne (Nat.add_left_cancel
              ((hidx_val r (Finset.mem_of_mem_erase hr_er)).symm.trans (congrArg Fin.val heq))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_gt r (Finset.mem_of_mem_erase hr_er)⟩⟩
          have hsub_sum' : ∑ k ∈ Slt.image idxFn, ζ k₀ k * v k ≤
              ∑ k ∈ (Finset.univ.filter (k₀ < ·)).erase idx_j, ζ k₀ k * v k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ mul_nonneg
              (hζ_nn (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2) (by linarith [(hv k).1])
          linarith
        have hpart : ∑ r ∈ Smain, term r = ∑ r ∈ Slt, term r + ∑ r ∈ Sgt, term r :=
          hS_erase ▸ (Finset.sum_filter_add_sum_filter_not (Smain.erase r_j)
            (fun r : Fin q ↦ r.succ.1 < j.1) term).symm
        linarith
  · push Not at hbad
    have h1 := hsum_img Smain Subset.rfl (1 + ε) fun r hr ↦ by
      have hpd := (Finset.mem_filter.mp hr).2
      have hrm : r.succ.1 ≤ m := le_min (Nat.lt_succ_iff.mp r.succ.isLt) (by omega)
      by_cases hpin : p = i ∧ r.succ.1 = n
      · have hbd : (ζ 0 (Fin.last n))⁻¹ / (1 + ε) ≤
            b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) := by
          by_contra hlt; push Not at hlt
          exact hbad r.succ.1
            ⟨Nat.succ_pos _, hrm, by simpa only [hpin, and_self, ↓reduceIte] using hlt⟩
        have hinv_le : (b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)))⁻¹ ≤
            (1 + ε) * ζ k₀ (idxFn r) := by
          rw [show k₀ = 0 from Fin.ext (by simp [k₀, hpin.1]),
            show idxFn r = Fin.last n from Fin.ext (by rw [hidx_val r hr, hpin.1, hpin.2]; simp),
            ← show ((ζ 0 (Fin.last n))⁻¹ / (1 + ε))⁻¹ = (1 + ε) * ζ 0 (Fin.last n) by field_simp]
          exact inv_anti₀ (div_pos (inv_pos.mpr hζ_pos) (by linarith)) hbd
        dsimp only [term]; rw [div_eq_mul_inv]
        exact (mul_le_mul (hxr_le r hr) hinv_le (inv_nonneg.mpr (hcomb.b_pos
          (hs'.slice (Nat.succ_pos r.1) (Fin.is_le r.succ))).le)
            (by linarith [(hv (idxFn r)).1])).trans_eq (by ring)
      · have hbd : b p (tupleSlice t (p - i) (p - i + r.succ.1) (Nat.le_add_right _ _)
              (by omega)) ≤ b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ)) := by
          by_contra hlt; push Not at hlt
          exact hbad r.succ.1 ⟨Nat.succ_pos _, hrm, by split_ifs; exact hlt⟩
        have hnn : 0 ≤ ζ k₀ (idxFn r) * v (idxFn r) :=
          mul_nonneg (hζ_nn (hidx_gt r hr)) (by linarith [(hv (idxFn r)).1])
        exact (hgood_term r hr hpin hbd).trans (by nlinarith)
    have hsum_le : ∑ r ∈ Smain, term r ≤
        (1 + ε) * ∑ j ∈ Finset.univ.filter (k₀ < ·), ζ k₀ j * v j :=
      h1.trans (mul_le_mul_of_nonneg_left (hsub_sum _ fun k hk ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_gt r hr⟩) (by linarith))
    have hx0_le : lam p * |x (s' 0)| ≤ (1 + ε) * (lam (i + k₀.1) * v k₀) := by
      have hnn : 0 ≤ lam (i + k₀.1) * v k₀ := mul_nonneg (hlam_nn _) (by linarith [(hv k₀).1])
      nlinarith
    calc lam p * |x (s' 0)| + ∑ r ∈ Smain, term r
        ≤ (1 + ε) * (lam (i + k₀.1) * v k₀ + ∑ j ∈ Finset.univ.filter (k₀ < ·), ζ k₀ j * v j) := by
          rw [mul_add]; exact add_le_add hx0_le hsum_le
      _ ≤ (1 + ε) * A := mul_le_mul_of_nonneg_left hA (by linarith)

private lemma norm_quotient_le_sup_of_sep (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (ζ : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hζ_pos : 0 < ζ 0 (Fin.last n))
    (hζ_tail : ∀ {j k : Fin (n + 1)} (hjk : j < k), (j, k) ≠ (0, Fin.last n) →
      ζ j k = (b (i + j.1) (tupleSlice t j.1 k.1 hjk.le (Fin.is_le k)))⁻¹)
    {v : Fin (n + 1) → ℝ} (hv : ∀ k, 4 / 5 ≤ v k ∧ v k ≤ 1) (hv_one : ∃ k₀, v k₀ = 1)
    (hsep : ∀ ε > 0, ∃ U : Fin (n + 1) → Set X,
      (∀ k, IsOpen (U k)) ∧ (∀ k, s k ∈ U k) ∧ (Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂)) ∧
      (∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
        (t' : Fin (q + 1) → X), IsNTuple G' t₀ p q t' →
        (if p = i ∧ q = n then b i t' < (ζ 0 (Fin.last n))⁻¹ / (1 + ε)
         else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))) →
        ∃ j : Fin (q + 1), t' j ∉ U ⟨p - i + j.1, by omega⟩)) :
    let e := tupleQuotientEquivPi (tripleNorm hcomb hlam_nn) hN (hs.injective hdisj)
    ‖e.symm v‖ ≤ ⨆ k : Fin (n + 1),
      quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1)) ζ k
        (e.symm v) := by
  classical
  dsimp only; let N := tripleNorm hcomb hlam_nn
  let e := tupleQuotientEquivPi N hN (hs.injective hdisj); let qz := e.symm v
  let zVal : Fin (n + 1) → ℝ := fun k ↦
    quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ k qz
  let A : ℝ := ⨆ k : Fin (n + 1), zVal k
  have hlam_ge : ∀ m, 1 ≤ lam m := fun m ↦
    le_of_tendsto hlam_tend (Filter.eventually_atTop.mpr ⟨m, fun _ hm ↦ hlam_anti hm⟩)
  have hζ_nn : ∀ {j k : Fin (n + 1)}, j < k → 0 ≤ ζ j k := fun {j k} hjk ↦ by
    by_cases htop : (j, k) = (0, Fin.last n)
    · cases htop; exact hζ_pos.le
    · rw [hζ_tail hjk htop]; exact inv_nonneg.mpr (hcomb.b_pos (ht.slice hjk (Fin.is_le k))).le
  have hzVal_eq : ∀ k, zVal k = lam (i + k.1) * v k +
      ∑ j ∈ Finset.univ.filter (k < ·), ζ k j * v j := fun k ↦ by simp [zVal, qz, e]
  have hzVal_le_A : ∀ k, zVal k ≤ A := fun k ↦ le_ciSup (Set.finite_range _).bddAbove k
  have h1_le_A : 1 ≤ A := by
    obtain ⟨k₀, hk₀⟩ := hv_one
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (k₀ < ·), ζ k₀ j * v j :=
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hζ_nn (Finset.mem_filter.mp hj).2) (by linarith [(hv j).1])
    exact (show 1 ≤ zVal k₀ by rw [hzVal_eq k₀, hk₀, mul_one]; linarith [hlam_ge (i + k₀.1)]).trans
      (hzVal_le_A k₀)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * A); have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨M, hiM, hM_lt⟩ := exists_nat_tail_lt hcomb.nine_lt_L hlam_tend (i + n) hε
  have htail_lt_eps : L ^ (-1 - 3 * (M : ℤ)) < ε := by linarith [hlam_ge M]
  obtain ⟨U, hU_open, hs_U, hU_disj, hU_avoid⟩ := hsep ε hε
  let V : Fin (n + 1) → Set X := fun k ↦
    U k ∩ (⋃ j ∈ (Finset.range (M + 1)).erase (i + k.1), ptOrbitClosure G (t₀ j))ᶜ
  have hs_V : ∀ k, s k ∈ V k := fun k ↦ ⟨hs_U k, by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_range, not_exists]
    rintro j ⟨hji, _⟩ hmem; exact (Set.disjoint_left.mp (hdisj hji.symm)) (hs.2 k) hmem⟩
  have hV_disj : Pairwise fun k₁ k₂ ↦ Disjoint (V k₁) (V k₂) :=
    fun _ _ hne ↦ (hU_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  choose f hf_one hf_zero hf_Icc using fun k : Fin (n + 1) ↦
    ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen ((hU_open k).inter
      (isClosed_biUnion_finset fun j _ ↦ isClosed_ptOrbitClosure G (t₀ j)).isOpen_compl) (hs_V k)
  let x : C₀(X, ℝ) := ∑ k : Fin (n + 1), v k • f k
  have hx_apply : ∀ z : X, x z = ∑ k : Fin (n + 1), v k * f k z := fun z ↦ by
    simp only [x, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hx_s : ∀ k : Fin (n + 1), x (s k) = v k := fun k ↦ by
    rw [hx_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [hf_zero j (s k) fun hm ↦ (Set.disjoint_left.mp (hV_disj hjk.symm)) (hs_V k) hm,
        mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk), hf_one k, mul_one]
  have hnorm_le : ‖qz‖ ≤ N x := by
    dsimp only [qz, e]
    rw [(tupleQuotientEquivPi_symm_eq_mk_iff N hN (hs.injective hdisj) v _).mpr hx_s]
    exact (Submodule.Quotient.norm_mk_le _ _).trans_eq (RenormedLattice.norm_eq N hN _)
  refine hnorm_le.trans ?_
  have hx_nonneg : ∀ z : X, 0 ≤ x z := fun z ↦ hx_apply z ▸
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [(hv k).1]) (hf_Icc k z).1
  have hx_le_of_not : ∀ (k : Fin (n + 1)) {z : X}, (∀ j ≠ k, z ∉ V j) → |x z| ≤ v k :=
    fun k {z} hnot ↦ by
      rw [abs_of_nonneg (hx_nonneg z), hx_apply, Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [hf_zero j z (hnot j hjk), mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      exact mul_le_of_le_one_right (by linarith [(hv k).1]) (hf_Icc k z).2
  have hx_abs : ∀ z : X, |x z| ≤ 1 := fun z ↦ by
    by_cases hex : ∃ k : Fin (n + 1), z ∈ V k
    · obtain ⟨k, hk⟩ := hex
      exact (hx_le_of_not k fun j hjk hj ↦
        (Set.disjoint_left.mp (hV_disj hjk)) hj hk).trans (hv k).2
    · push Not at hex
      rw [hx_apply, Finset.sum_eq_zero fun k _ ↦ by rw [hf_zero k z (hex k), mul_zero], abs_zero]
      exact zero_le_one
  have hx_pt_notV : ∀ {m : ℕ} {z : X} (k : Fin (n + 1)),
      m ≤ M → m ≠ i + k.1 → z ∈ ptOrbitClosure G (t₀ m) → z ∉ V k := fun {m z} k hmM hne hz hm ↦
    hm.2 (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩) hz)
  have hx_pt_le : ∀ (k : Fin (n + 1)) {z : X}, z ∈ ptOrbitClosure G (t₀ (i + k.1)) →
      |x z| ≤ v k := fun k {z} hz ↦ hx_le_of_not k fun j hjk ↦
    hx_pt_notV j (by have := k.isLt; omega) (fun h ↦ hjk.symm (Fin.ext (by omega))) hz
  have hx_pt_zero : ∀ {m : ℕ} {z : X},
      m ≤ M → (∀ k : Fin (n + 1), m ≠ i + k.1) → z ∈ ptOrbitClosure G (t₀ m) → x z = 0 :=
    fun {m z} hmM hne hz ↦ hx_apply z ▸
      Finset.sum_eq_zero fun k _ ↦ by rw [hf_zero k z (hx_pt_notV k hmM (hne k) hz), mul_zero]
  rw [tripleNorm_le_iff]; intro p q s' hs'
  have hs'_pt : ∀ r : Fin (q + 1), s' r ∈ ptOrbitClosure G (t₀ (p + r.1)) := fun r ↦
    gPrimeOrbit_subset_ptOrbitClosure G' _ (hs'.2 r)
  let term : Fin q → ℝ := fun r ↦
    |x (s' r.succ)| / b p (tupleSlice s' 0 r.succ.1 (Nat.zero_le _) (Fin.is_le r.succ))
  have htail_bound : ∀ S : Finset (Fin q), (∀ r ∈ S, M + 1 ≤ p + r.succ.1) →
      ∑ r ∈ S, term r < ε := fun S hS ↦ lt_of_le_of_lt (Finset.sum_le_sum fun r _ ↦ by
    dsimp only [term]; rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (hcomb.b_pos
      (hs'.slice (Nat.succ_pos r.1) (Fin.is_le r.succ))).le) (hx_abs _))
    ((sum_inv_b_tail_lt hcomb hs' M S hS).trans htail_lt_eps)
  have heps_le : ε ≤ δ / 2 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith
  have heps_A : ε * A = δ / 2 := by dsimp only [ε]; field_simp
  rw [rhoTupleFun_def]; change lam p * |x (s' 0)| + ∑ r : Fin q, term r ≤ A + δ
  by_cases hpM : M < p
  · have hx0_le : lam p * |x (s' 0)| ≤ A := by
      by_cases hex : ∃ k : Fin (n + 1), s' 0 ∈ V k
      · obtain ⟨k, hk⟩ := hex
        have hxk := hx_le_of_not k fun j hjk hj ↦ (Set.disjoint_left.mp (hV_disj hjk)) hj hk
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (k < ·), ζ k j * v j :=
          Finset.sum_nonneg fun j hj ↦ mul_nonneg (hζ_nn (Finset.mem_filter.mp hj).2)
            (by linarith [(hv j).1])
        calc lam p * |x (s' 0)| ≤ lam (i + k.1) * v k :=
              mul_le_mul (hlam_anti (by have := k.isLt; omega)) hxk (abs_nonneg _) (hlam_nn _)
          _ ≤ zVal k := by rw [hzVal_eq k]; linarith
          _ ≤ A := hzVal_le_A k
      · push Not at hex
        have h0 : x (s' 0) = 0 := hx_apply (s' 0) ▸
          Finset.sum_eq_zero fun k _ ↦ by rw [hf_zero k (s' 0) (hex k), mul_zero]
        rw [h0, abs_zero, mul_zero]; linarith
    have htail := htail_bound Finset.univ fun r _ ↦ by simp only [Fin.val_succ]; omega
    linarith
  · push Not at hpM
    by_cases hpin_range : p < i ∨ i + n < p
    · have hx0 : x (s' 0) = 0 :=
        hx_pt_zero hpM (fun k ↦ by have := k.isLt; omega) (by simpa using hs'_pt 0)
      have hsum_lt := sum_rho_tail_lt_eighth hcomb hs' hx_abs Finset.univ
      rw [hx0, abs_zero, mul_zero, zero_add]; linarith
    · push Not at hpin_range
      rcases eq_or_lt_of_le hpin_range.2 with rfl | hp_lt
      · have hx0 : lam (i + n) * |x (s' 0)| ≤ A := by
          have hzn : zVal (Fin.last n) = lam (i + n) * v (Fin.last n) := by
            have hempty : Finset.univ.filter (Fin.last n < ·) = ∅ := by ext j; simp [Fin.le_last]
            simp [hzVal_eq (Fin.last n), hempty]
          exact ((mul_le_mul_of_nonneg_left (hx_pt_le (Fin.last n) (by simpa using hs'_pt 0))
            (hlam_nn (i + n))).trans_eq hzn.symm).trans (hzVal_le_A (Fin.last n))
        let Stail : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ M + 1 ≤ i + n + r.succ.1
        have hsum_eq : ∑ r : Fin q, term r = ∑ r ∈ Stail, term r :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ by
            have hleM : i + n + r.succ.1 ≤ M := by simpa [Stail, Finset.mem_filter] using hr
            simp [term, hx_pt_zero hleM (fun k ↦ by simp only [Fin.val_succ]; omega)
              (hs'_pt r.succ)]).symm
        have htail := htail_bound Stail fun _ hr ↦ (Finset.mem_filter.mp hr).2
        linarith
      · have hip : i ≤ p := hpin_range.1
        let Smain : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ p + r.succ.1 ≤ i + n
        let Stail : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ M + 1 ≤ p + r.succ.1
        have hsplit : ∑ r : Fin q, term r = ∑ r ∈ Smain, term r + ∑ r ∈ Stail, term r := by
          have hdisj_S : Disjoint Smain Stail := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [← Finset.sum_union hdisj_S]
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
          simp only [Smain, Stail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_le] at hr; dsimp only [term]
          rw [hx_pt_zero (by omega) (fun k ↦ by have := k.isLt; omega) (hs'_pt r.succ),
            abs_zero, zero_div]
        have htail := htail_bound Stail fun _ hr ↦ (Finset.mem_filter.mp hr).2
        have hmain := norm_quotient_main_case_le hcomb hlam_nn hlam_ge hip hp_lt ht hs' hs'_pt ζ
          hζ_pos hζ_nn hζ_tail hv zVal A hzVal_eq hzVal_le_A h1_le_A hε hx_abs hx_pt_le
          fun {d} hd1 hdq hpd hbad ↦ by
            obtain ⟨j, hj⟩ := hU_avoid p d hip hp_lt hd1 hpd _
              (hs'.slice (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hdq)
              (by by_cases hpin : p = i ∧ d = n
                  · simp only [hpin] at hbad ⊢; exact hbad
                  · simpa [hpin] using hbad)
            refine ⟨j, hx_apply (s' ⟨j.1, by omega⟩) ▸ Finset.sum_eq_zero fun k _ ↦ ?_⟩
            have hj_lt : j.1 < q + 1 := by have := j.isLt; omega
            rw [hf_zero k (s' ⟨j.1, hj_lt⟩) fun hmem ↦ ?_, mul_zero]
            by_cases hk : k = ⟨p - i + j.1, by omega⟩
            · subst hk; exact hj (by simpa [tupleSlice_apply] using hmem.1)
            · exact hx_pt_notV (m := p + j.1) k (by have := j.isLt; omega)
                (fun heq ↦ hk (Fin.ext (by dsimp; omega))) (hs'_pt ⟨j.1, hj_lt⟩) hmem
        linarith

end UpperComb

end QuotientUpperBound

section QuotientNormAndDual

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

theorem norm_linearComb_of_sup_zeta (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N)
    {lam : ℕ → ℝ} (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) {i n : ℕ}
    {s : Fin (n + 1) → X} (hs_inj : Function.Injective s)
    (ζ : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hζ_bounds : ∀ j k : Fin (n + 1), j < k →
      0 ≤ ζ j k ∧ ζ j k ≤ (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)))
    (hrow_norm : ∀ k : Fin (n + 1),
      ‖quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ k‖ ≤ 1)
    (hsup : ‖(tupleQuotientEquivPi N hN hs_inj).symm
        (upperTriDiagSolution (fun m ↦ lam (i + m.1)) ζ)‖ =
      ⨆ k : Fin (n + 1), quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ k
        ((tupleQuotientEquivPi N hN hs_inj).symm
          (upperTriDiagSolution (fun m ↦ lam (i + m.1)) ζ)))
    {β : Fin (n + 1) → ℝ} (hβ : ∀ k, |1 - β k| ≤ 1 / 5) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (s k)‖ =
      ∑ k : Fin (n + 1), β k * upperTriDiagSolution (fun m ↦ lam (i + m.1)) ζ k := by
  let e := tupleQuotientEquivPi N hN hs_inj
  let z₀ := upperTriDiagSolution (fun m ↦ lam (i + m.1)) ζ
  have hz₀_norm : ‖e.symm z₀‖ = 1 := by
    have hval : ∀ k : Fin (n + 1),
        quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ k (e.symm z₀) = 1 := fun k ↦ by
      rw [quotientRowFunctional_symm_apply]
      exact upperTriDiagSolution_spec (lam := fun m ↦ lam (i + m.1)) ζ
        (fun m ↦ by linarith [(hlam_bounds (i + m.1)).1]) k
    rw [hsup, iSup_congr hval, ciSup_const]
  rw [← norm_quotientLinearComb_eq N hN hs_inj β]
  let inst := Submodule.Quotient.normedAddCommGroup (vanishSubmodule N hN s)
    (hS := isClosed_vanishSubmodule N hN s)
  exact @norm_dual_eq_sum_mul_upperTriDiagSolution _ inst _ _ (fun m ↦ lam (i + m.1))
    (fun m ↦ hlam_bounds (i + m.1)) ζ hζ_bounds e.symm
    (quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ)
    (fun k v ↦ quotientRowFunctional_symm_apply N hN hs_inj _ _ k v) hz₀_norm hrow_norm β hβ
    (quotientLinearComb N hN s β) (quotientLinearComb_symm_apply N hN hs_inj β)

/-- Dual-norming coordinate vector `a(t) : Fin (n + 1) → ℝ` obtained by backward Gaussian
elimination on the upper-triangular matrix `(lam (i + k), zetaMatrixOfTuple b i t)`. -/
@[expose] noncomputable def aVec {X : Type*} (lam : ℕ → ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) :
    Fin (n + 1) → ℝ :=
  upperTriDiagSolution (fun k : Fin (n + 1) ↦ lam (i + k.1)) (zetaMatrixOfTuple b i t)

theorem aVec_def {X : Type*} (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) : aVec lam b i t =
      upperTriDiagSolution (fun k : Fin (n + 1) ↦ lam (i + k.1)) (zetaMatrixOfTuple b i t) := rfl

section NormDualComb

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}

theorem quotient_norm_eq_sup_of_sep (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hs : IsNTildeTuple G t₀ i n s) (ζ : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hζ_pos : 0 < ζ 0 (Fin.last n))
    (hζ_tail : ∀ {j k : Fin (n + 1)} (hjk : j < k), (j, k) ≠ (0, Fin.last n) →
      ζ j k = (b (i + j.1) (tupleSlice t j.1 k.1 hjk.le (Fin.is_le k)))⁻¹)
    (hrow_norm : ∀ k : Fin (n + 1),
      ‖quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1)) ζ k‖ ≤ 1)
    (hsep : ∀ ε > 0, ∃ U : Fin (n + 1) → Set X,
      (∀ k, IsOpen (U k)) ∧ (∀ k, s k ∈ U k) ∧ (Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂)) ∧
      (∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
        (t' : Fin (q + 1) → X), IsNTuple G' t₀ p q t' →
        (if p = i ∧ q = n then b i t' < (ζ 0 (Fin.last n))⁻¹ / (1 + ε)
         else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))) →
        ∃ j : Fin (q + 1), t' j ∉ U ⟨p - i + j.1, by omega⟩))
    {u : Fin (n + 1) → ℝ} (hu : ∀ k, 4 / 5 ≤ u k ∧ u k ≤ 1) :
    let e := tupleQuotientEquivPi (tripleNorm hcomb hlam_nn) hN (hs.injective hdisj)
    ‖e.symm u‖ = ⨆ k : Fin (n + 1),
      quotientRowFunctional (tripleNorm hcomb hlam_nn) hN s (fun m ↦ lam (i + m.1)) ζ k
        (e.symm u) := by
  dsimp only; let N := tripleNorm hcomb hlam_nn
  let e := tupleQuotientEquivPi N hN (hs.injective hdisj)
  let row := quotientRowFunctional N hN s (fun m ↦ lam (i + m.1)) ζ
  refine le_antisymm ?_ (ciSup_le fun k ↦ ?_)
  · let M_u : ℝ := Finset.univ.sup' Finset.univ_nonempty u
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    have hM_ge : 4 / 5 ≤ M_u := (hu k₀).1.trans hk₀.symm.le
    have hM_le : M_u ≤ 1 := Finset.sup'_le _ _ fun k _ ↦ (hu k).2
    have hM_pos : 0 < M_u := by linarith
    let v : Fin (n + 1) → ℝ := M_u⁻¹ • u
    have hv : ∀ k, 4 / 5 ≤ v k ∧ v k ≤ 1 := fun k ↦ by
      simp only [v, Pi.smul_apply, smul_eq_mul]
      exact ⟨(hu k).1.trans (le_mul_of_one_le_left (by linarith [(hu k).1])
        ((one_le_inv₀ hM_pos).mpr hM_le)),
        (inv_mul_le_one₀ hM_pos).mpr (Finset.le_sup' u (Finset.mem_univ k))⟩
    have hsup := norm_quotient_le_sup_of_sep hcomb hlam_nn (hN := hN) hlam_anti hlam_tend hdisj ht
      hs ζ hζ_pos hζ_tail hv ⟨k₀, by dsimp [v]; rw [← hk₀, inv_mul_cancel₀ hM_pos.ne']⟩ hsep
    rw [show ‖e.symm u‖ = M_u * ‖e.symm v‖ by rw [show u = M_u • v by
      simp [v, smul_smul, hM_pos.ne'], map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos],
      mul_comm]
    refine (mul_le_mul_of_nonneg_right hsup hM_pos.le).trans
      ((le_div_iff₀ hM_pos).mp (ciSup_le fun k ↦ (le_div_iff₀ hM_pos).mpr ?_))
    rw [show row k (e.symm v) * M_u = row k (e.symm u) by
      dsimp only [v]; rw [map_smul, map_smul, smul_eq_mul, mul_right_comm,
        inv_mul_cancel₀ hM_pos.ne', one_mul]]
    exact le_ciSup (f := fun j ↦ row j (e.symm u)) (Set.finite_range _).bddAbove k
  · calc row k (e.symm u) ≤ |row k (e.symm u)| := le_abs_self _
      _ ≤ ‖row k‖ * ‖e.symm u‖ := (row k).le_opNorm _
      _ ≤ 1 * ‖e.symm u‖ := mul_le_mul_of_nonneg_right (hrow_norm k) (norm_nonneg _)
      _ = ‖e.symm u‖ := one_mul _

/-- On `TupleQuotient (tripleNorm hcomb hlam_nn) hN t`, the quotient norm of `e.symm u`
(`u ∈ [4 / 5, 1]^(n + 1)`) equals `⨆ k, zStarRow ... t k (e.symm u)`. -/
theorem quotient_norm_eq_sup_zStar (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {u : Fin (n + 1) → ℝ}
    (hu : ∀ k, 4 / 5 ≤ u k ∧ u k ≤ 1) :
    let e := tupleQuotientEquivPi (tripleNorm hcomb hlam_nn) hN (ht.injective hdisj)
    ‖e.symm u‖ =
      ⨆ k : Fin (n + 1), zStarRow (tripleNorm hcomb hlam_nn) hN lam b i t k (e.symm u) := by
  have hζ_last : zetaMatrixOfTuple b i t 0 (Fin.last n) = (b i t)⁻¹ :=
    zetaMatrixOfTuple_zero_last b ht.1 i t
  refine quotient_norm_eq_sup_of_sep hcomb hlam_nn hlam_anti hlam_tend hdisj ht ht.isNTildeTuple
    (zetaMatrixOfTuple b i t) (hζ_last ▸ inv_pos.mpr (hcomb.b_pos ht))
    (fun hjk _ ↦ zetaMatrixOfTuple_of_lt b i t hjk) (norm_zStarRow_le_one hcomb hlam_nn hG' ht)
    (fun ε hε ↦ ?_) hu
  obtain ⟨U, hU_open, ht_U, hU_disj, hU_avoid⟩ :=
    exists_disjoint_nbhd_avoiding_pqExceptional hcomb hG hdisj ht
  refine ⟨U, hU_open, ht_U, hU_disj, fun p q hip hp hq hpq t' ht' hcond ↦ hU_avoid p q hip hp hq hpq
    t' ((isPQExceptional_iff _ _ _ _ _ hip hp hq hpq _).mpr ⟨ht', ?_⟩)⟩
  split_ifs at hcond with hpin
  · have hb_eq : b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega)) =
        b i t := (congrArg (fun a ↦ b a (tupleSlice t (p - i) (p - i + q)
      (Nat.le_add_right _ _) (by omega))) hpin.1).trans (b_cast_eq b (by omega) i _ _ fun r ↦ by
        simp only [tupleSlice_apply]; congr 1; ext; simp [hpin.1])
    rw [hb_eq, hpin.1]; exact hcond.trans (by
      rw [show (zetaMatrixOfTuple b i t 0 (Fin.last n))⁻¹ = b i t by rw [hζ_last, inv_inv]]
      exact div_lt_self (hcomb.b_pos ht) (by linarith))
  · exact hcond

/-- Every coordinate of `aVec lam b i t` lies in `[4 / 5, 1]`. -/
theorem aVec_mem_Icc (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (k : Fin (n + 1)) :
    (4 / 5 : ℝ) ≤ aVec lam b i t k ∧ aVec lam b i t k ≤ 1 :=
  upperTriDiagSolution_mem_Icc (fun m ↦ hlam_bounds (i + m.1))
    (fun _ _ hjk ↦ zetaMatrixOfTuple_bounds hcomb ht hjk) k

/-- For `t : IsNTuple G' t₀ i n t` and weights `β` satisfying `|1 - β k| ≤ 1 / 5`,
`‖∑ k, β k • evalRenormed _ _ (t k)‖ = ∑ k, β k * aVec lam b i t k`. -/
theorem norm_linearComb_evalRenormed_eq_dot_aVec (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)}
    (hlam_anti : Antitone lam) (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t)
    {β : Fin (n + 1) → ℝ} (hβ : ∀ k, |1 - β k| ≤ 1 / 5) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ =
      ∑ k : Fin (n + 1), β k * aVec lam b i t k :=
  norm_linearComb_of_sup_zeta (tripleNorm hcomb hlam_nn) hN hlam_bounds (ht.injective hdisj)
    (zetaMatrixOfTuple b i t) (fun _ _ hjk ↦ zetaMatrixOfTuple_bounds hcomb ht hjk)
    (norm_zStarRow_le_one hcomb hlam_nn hG' ht)
    (quotient_norm_eq_sup_zStar hcomb hlam_nn hlam_anti hlam_tend hG' hG hdisj ht
      (aVec_mem_Icc hcomb hlam_bounds ht)) hβ

/-- Version of `norm_linearComb_evalRenormed_eq_dot_aVec` for weights `β k ∈ [4 / 5, 1]`. -/
theorem norm_linearComb_evalRenormed_eq_dot_aVec_Icc
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t)
    {β : Fin (n + 1) → ℝ} (hβ : ∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ =
      ∑ k : Fin (n + 1), β k * aVec lam b i t k :=
  norm_linearComb_evalRenormed_eq_dot_aVec hcomb hlam_nn hlam_anti hlam_tend hlam_bounds hG' hG
    hdisj ht fun k ↦ abs_le.mpr ⟨by linarith [(hβ k).2], by linarith [(hβ k).1]⟩

private lemma zetaMatrixOfTuple_eq_of_orbitClosure
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} {t s : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) (hs : IsNTuple G' t₀ i n s)
    (heq : orbitClosure G t = orbitClosure G s) :
    zetaMatrixOfTuple b i t = zetaMatrixOfTuple b i s := by
  ext j k; by_cases hjk : j < k
  · rw [zetaMatrixOfTuple_of_lt b i t hjk, zetaMatrixOfTuple_of_lt b i s hjk]
    exact congrArg Inv.inv ((hcomb.b_eq_iff_orbitClosure (ht.slice hjk (Fin.is_le k))
      (hs.slice hjk (Fin.is_le k))).mpr (orbitClosure_tupleSlice_eq heq _ _ hjk.le (Fin.is_le k)))
  · rw [zetaMatrixOfTuple_of_not_lt b i t hjk, zetaMatrixOfTuple_of_not_lt b i s hjk]

/-- For almost-equivalent tuples `t, s : IsNTuple G' t₀ i n`, coordinate `0` of `aVec` separates
orbit closures: `aVec lam b i t 0 = aVec lam b i s 0 ↔ orbitClosure G t = orbitClosure G s`. -/
theorem aVec_zero_eq_iff_orbitClosure_of_almostEquiv
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_ne : ∀ j : ℕ, lam j ≠ 0) {i n : ℕ}
    {t s : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (hs : IsNTuple G' t₀ i n s)
    (halm : IsAlmostEquiv G t s) :
    aVec lam b i t 0 = aVec lam b i s 0 ↔ orbitClosure G t = orbitClosure G s := by
  have hn1 : 1 ≤ n := ht.1
  have hlastIdx : (⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by simp)
  have hζ_eq : ∀ j k : Fin (n + 1), (j, k) ≠ (0, Fin.last n) →
      zetaMatrixOfTuple b i t j k = zetaMatrixOfTuple b i s j k := fun j k hne ↦ by
    by_cases hjk : j < k
    · rw [zetaMatrixOfTuple_of_lt b i t hjk, zetaMatrixOfTuple_of_lt b i s hjk]
      exact congrArg Inv.inv ((hcomb.b_eq_iff_orbitClosure (ht.slice hjk (Fin.is_le k))
        (hs.slice hjk (Fin.is_le k))).mpr (halm.orbitClosure_tupleSlice_eq hjk hne))
    · rw [zetaMatrixOfTuple_of_not_lt b i t hjk, zetaMatrixOfTuple_of_not_lt b i s hjk]
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · refine (hcomb.b_eq_iff_orbitClosure ht hs).mp ?_; by_contra hb_ne
    have hζ_ne : zetaMatrixOfTuple b i t 0 ⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ≠
        zetaMatrixOfTuple b i s 0 ⟨(n + 1) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
      rw [hlastIdx, zetaMatrixOfTuple_zero_last b hn1 i t, zetaMatrixOfTuple_zero_last b hn1 i s]
      exact fun h ↦ hb_ne (inv_injective h)
    exact upperTriDiagSolution_diff_zero_of_diff_last (by omega) (fun m ↦ hlam_ne (i + m.1)) rfl
      (fun j k hne ↦ hζ_eq j k (by simpa [Fin.last] using hne)) hζ_ne h0
  · simp [aVec, zetaMatrixOfTuple_eq_of_orbitClosure hcomb ht hs heq]

/-- For almost-equivalent tuples `t, s`, `aVec lam b i₁ t = aVec lam b i₂ s` iff
`i₁ = i₂ ∧ orbitClosure G t = orbitClosure G s` (when `lam` is strictly decreasing and nonzero). -/
theorem aVec_eq_iff_orbitClosure_of_almostEquiv (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_strict : StrictAnti lam) (hlam_ne : ∀ j : ℕ, lam j ≠ 0) {i₁ i₂ n : ℕ}
    {t s : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i₁ n t) (hs : IsNTuple G' t₀ i₂ n s)
    (halm : IsAlmostEquiv G t s) :
    aVec lam b i₁ t = aVec lam b i₂ s ↔ i₁ = i₂ ∧ orbitClosure G t = orbitClosure G s := by
  refine ⟨fun ha ↦ ?_, fun ⟨hi, heq⟩ ↦ ?_⟩
  · have hlast := congrFun ha (Fin.last n); simp only [aVec, upperTriDiagSolution_last] at hlast
    have hi : i₁ = i₂ := by have := hlam_strict.injective (inv_injective hlast); omega
    subst hi
    exact ⟨rfl, (aVec_zero_eq_iff_orbitClosure_of_almostEquiv hcomb hlam_ne ht hs halm).mp
      (congrFun ha 0)⟩
  · subst hi; simp [aVec, zetaMatrixOfTuple_eq_of_orbitClosure hcomb ht hs heq]

/-- For length-`2` tuples (`n = 1`), `aVec lam b i₁ t = aVec lam b i₂ s` unconditionally iff
`i₁ = i₂ ∧ orbitClosure G t = orbitClosure G s`. -/
theorem aVec_eq_iff_orbitClosure_length_two (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    (hlam_strict : StrictAnti lam) (hlam_ne : ∀ j : ℕ, lam j ≠ 0) {i₁ i₂ : ℕ}
    {t s : Fin 2 → X} (ht : IsNTuple G' t₀ i₁ 1 t) (hs : IsNTuple G' t₀ i₂ 1 s) :
    aVec lam b i₁ t = aVec lam b i₂ s ↔ i₁ = i₂ ∧ orbitClosure G t = orbitClosure G s := by
  refine ⟨fun ha ↦ ?_, fun ⟨hi, heq⟩ ↦ ?_⟩
  · have hlast := congrFun ha (Fin.last 1); simp only [aVec, upperTriDiagSolution_last] at hlast
    have hi : i₁ = i₂ := by have := hlam_strict.injective (inv_injective hlast); omega
    subst hi; refine ⟨rfl, (hcomb.b_eq_iff_orbitClosure ht hs).mp ?_⟩; by_contra hb_ne
    have hζ_eq : ∀ j k : Fin 2, (j, k) ≠ (0, 1) →
        zetaMatrixOfTuple b i₁ t j k = zetaMatrixOfTuple b i₁ s j k := fun j k hne ↦ by
      by_cases hjk : j < k
      · have hlt : j.1 < k.1 := hjk; have hj := j.isLt; have hk := k.isLt
        exact absurd (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega))
          (Fin.ext (by simp only [Fin.val_one]; omega))) hne
      · rw [zetaMatrixOfTuple_of_not_lt b i₁ t hjk, zetaMatrixOfTuple_of_not_lt b i₁ s hjk]
    have hζ_ne : zetaMatrixOfTuple b i₁ t 0 1 ≠ zetaMatrixOfTuple b i₁ s 0 1 := by
      change zetaMatrixOfTuple b i₁ t 0 (Fin.last 1) ≠ zetaMatrixOfTuple b i₁ s 0 (Fin.last 1)
      rw [zetaMatrixOfTuple_zero_last b le_rfl i₁ t, zetaMatrixOfTuple_zero_last b le_rfl i₁ s]
      exact fun h ↦ hb_ne (inv_injective h)
    exact upperTriDiagSolution_diff_zero_of_diff_last (by omega : 2 ≤ 2)
      (fun m ↦ hlam_ne (i₁ + m.1)) rfl hζ_eq hζ_ne (congrFun ha 0)
  · subst hi; simp [aVec, zetaMatrixOfTuple_eq_of_orbitClosure hcomb ht hs heq]

/-- If `s` has equal `orbitClosure G` to `t : IsNTuple G' t₀ i n`, then
`‖∑ k, β k • evalRenormed _ _ (s k)‖ = ∑ k, β k * aVec lam b i t k`. -/
theorem norm_linearComb_evalRenormed_eq_dot_aVec_of_orbitClosure
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X}
    (hst : orbitClosure G s = orbitClosure G t) {β : Fin (n + 1) → ℝ}
    (hβ : ∀ k, |1 - β k| ≤ 1 / 5) :
    ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ =
      ∑ k : Fin (n + 1), β k * aVec lam b i t k :=
  (norm_linearComb_evalRenormed_eq_of_orbitClosure hcomb hlam_nn hG' hst β).trans
    (norm_linearComb_evalRenormed_eq_dot_aVec hcomb hlam_nn hlam_anti hlam_tend hlam_bounds hG' hG
      hdisj ht hβ)

end NormDualComb

end QuotientNormAndDual

end Papers.arxiv_2405_11148

end
