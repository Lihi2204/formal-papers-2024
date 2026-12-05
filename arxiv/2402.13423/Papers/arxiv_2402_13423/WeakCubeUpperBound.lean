module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_13423.SausageChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper Bound on the Diagonal Weak Poset Ramsey Number $\mathrm{R}^{\mathrm{w}}(Q_n, Q_n)$

Complete formalization of Section 5.2 (variational binary-entropy constant) and Section 5.3
(majority-color pigeonhole reduction, binomial tilt estimates, and Theorem 5) of *Diagonal poset
Ramsey numbers* (`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter under standard Lean
axioms:

1. **Majority-color pigeonhole reduction on the sausage chain** (Section 5.3):
   `isWeakPosetRamsey2_of_sausageChain`, `weakPosetRamsey2_le_of_sausageChain`, and concrete
   instantiation `sausageChain_ten_witness`.
2. **Base-$2$ binary entropy, variational integral constant, and binomial tilt bounds**
   (Sections 5.2–5.3): `binEntropyBase2`, `binEntropyBase2_le_linear`, `integral_binEntropyBase2`,
   `weakCube_entropy_integral_const`, `logb_two_choose_le`, `two_mul_sum_sausageStepSize_le`.
3. **Diagonal weak Boolean-lattice Ramsey upper bound $\mathrm{R}^{\mathrm{w}}(Q_n, Q_n) \le
   0.96 n^2$**: `isWeakPosetRamsey2_floor_of_ge`, `weakPosetRamsey2_finset_fin_le_of_ge`,
   `weakPosetRamseyDiag_two_finset_fin_le_of_ge`, `weakPosetRamsey2_finset_fin_eventually_le`,
   `weakPosetRamseyDiag_two_finset_fin_eventually_le`.

## Main declarations

* `Papers.«arxiv-2402.13423».isWeakPosetRamsey2_of_sausageChain`,
  `Papers.«arxiv-2402.13423».weakPosetRamsey2_le_of_sausageChain`,
  `Papers.«arxiv-2402.13423».sausageChain_ten_witness`.
* `Papers.«arxiv-2402.13423».binEntropyBase2`,
  `Papers.«arxiv-2402.13423».binEntropyBase2_le_linear`,
  `Papers.«arxiv-2402.13423».integral_binEntropyBase2`,
  `Papers.«arxiv-2402.13423».weakCube_entropy_integral_const`,
  `Papers.«arxiv-2402.13423».logb_two_choose_le`,
  `Papers.«arxiv-2402.13423».two_mul_sum_sausageStepSize_le`.
* `Papers.«arxiv-2402.13423».isWeakPosetRamsey2_floor_of_ge`,
  `Papers.«arxiv-2402.13423».weakPosetRamsey2_finset_fin_le_of_ge`,
  `Papers.«arxiv-2402.13423».weakPosetRamseyDiag_two_finset_fin_le_of_ge`,
  `Papers.«arxiv-2402.13423».weakPosetRamsey2_finset_fin_eventually_le`,
  `Papers.«arxiv-2402.13423».weakPosetRamseyDiag_two_finset_fin_eventually_le`.

## Source correspondence

Corresponds to `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`):
* Theorem 5 (lines 282–284) & Section 5.3 (lines 776–833):
  `isWeakPosetRamsey2_of_sausageChain`, `weakPosetRamsey2_le_of_sausageChain`,
  `logb_two_choose_le`, `two_mul_sum_sausageStepSize_le`, `isWeakPosetRamsey2_floor_of_ge`,
  `weakPosetRamsey2_finset_fin_le_of_ge`, `weakPosetRamseyDiag_two_finset_fin_le_of_ge`,
  `weakPosetRamsey2_finset_fin_eventually_le`, `weakPosetRamseyDiag_two_finset_fin_eventually_le`.
* Section 5.2 (lines 737–747, variational entropy inequality line 745): `binEntropyBase2`,
  `binEntropyBase2_le_linear`, `integral_binEntropyBase2`, `weakCube_entropy_integral_const`.
-/

public section

namespace Papers.arxiv_2402_13423

open Order

/-! ### 1. Majority-Color Pigeonhole in the Sausage Chain -/

section SausageChainRamsey

private lemma choose_le_choose_of_le_half {n j m : ℕ} (hjm : j ≤ m) (hm : m ≤ n / 2) :
    n.choose j ≤ n.choose m := by
  induction m with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma fin_strictMono_id_le {s M : ℕ} {g : Fin s → Fin M} (hg : StrictMono g) :
    ∀ u : Fin s, u.1 ≤ (g u).1 := by
  intro ⟨u, hu⟩
  induction u with
  | zero => exact Nat.zero_le _
  | succ u ih =>
    have hlt : (g ⟨u, Nat.lt_of_succ_lt hu⟩).1 < (g ⟨u + 1, hu⟩).1 :=
      hg (show (⟨u, Nat.lt_of_succ_lt hu⟩ : Fin s) < ⟨u + 1, hu⟩ from Nat.lt_succ_self u)
    have hle : u ≤ (g ⟨u, Nat.lt_of_succ_lt hu⟩).1 := ih (Nat.lt_of_succ_lt hu)
    change u + 1 ≤ (g ⟨u + 1, hu⟩).1
    omega

private lemma choose_le_majority_filter_card {n i : ℕ} {α : Type*} {S : Finset α}
    (hS : S.card = 2 ^ sausageStepSize n i - 1) {χ : α → Bool}
    (hmaj : S.card ≤ 2 * (S.filter fun X ↦ χ X = true).card) :
    n.choose i ≤ (S.filter fun X ↦ χ X = true).card := by
  set c₀ := Nat.clog 2 (n.choose i)
  have hpow : n.choose i ≤ 2 ^ c₀ := Nat.le_pow_clog (by decide) (n.choose i)
  have hScard : S.card = 2 * 2 ^ c₀ - 1 := by rw [hS, sausageStepSize_def, pow_succ']
  have hpos : 1 ≤ 2 ^ c₀ := Nat.one_le_two_pow
  omega

private lemma hasMonoWeakPosetCopy_of_red_majority {n k N : ℕ}
    (hk : 2 * k ≤ n) (hk1 : k + 1 ≤ n)
    (hN : (n - k + 1) * n + 2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N)
    (χ : Finset (Fin N) → Bool)
    (hmaj_sum :
      let sz : Fin (k + 1) → ℕ := fun i ↦ sausageStepSize n i.1
      k + 1 ≤
        ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
          (lowerSausage N sz i).card ≤
            2 * ((lowerSausage N sz i).filter fun X ↦ χ X = true).card).card +
        ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
          (upperSausage N sz i).card ≤
            2 * ((upperSausage N sz i).filter fun X ↦ χ X = true).card).card) :
    HasMonoWeakPosetCopy (Finset (Fin n)) χ false ∨
      HasMonoWeakPosetCopy (Finset (Fin n)) χ true := by
  set sz : Fin (k + 1) → ℕ := fun i ↦ sausageStepSize n i.1
  have h2sum : 2 * ∑ i, sz i ≤ N := (Nat.le_add_left _ _).trans hN
  have h1sum : ∑ i, sz i ≤ N := by omega
  set Lred := (Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
    (lowerSausage N sz i).card ≤ 2 * ((lowerSausage N sz i).filter fun X ↦ χ X = true).card
  set Ured := (Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
    (upperSausage N sz i).card ≤ 2 * ((upperSausage N sz i).filter fun X ↦ χ X = true).card
  let s := min (k + 1) Lred.card
  have hs_le_L : s ≤ Lred.card := min_le_right _ _
  have hs_le_k1 : s ≤ k + 1 := min_le_left _ _
  have hr_le_U : k + 1 - s ≤ Ured.card := by
    have hsum : k + 1 ≤ Lred.card + Ured.card := hmaj_sum; omega
  obtain ⟨I, hIL, hIcard⟩ := Finset.exists_subset_card_eq hs_le_L
  obtain ⟨J, hJU, hJcard⟩ := Finset.exists_subset_card_eq hr_le_U
  let t := n - (k + 1 - s)
  have hst : s ≤ t := by omega
  have htn : t ≤ n := Nat.sub_le _ _
  have hnt : n - t = k + 1 - s := by omega
  let eI : Fin s ≃o {x // x ∈ I} := I.orderIsoOfFin hIcard
  let eJ : Fin (n - t) ≃o {x // x ∈ J} := J.orderIsoOfFin (hJcard.trans hnt.symm)
  have hgI_mono : StrictMono (fun u : Fin s ↦ (eI u).1) := fun a b hab ↦ eI.strictMono hab
  have hgJ_mono : StrictMono (fun v : Fin (n - t) ↦ (eJ v).1) := fun a b hab ↦ eJ.strictMono hab
  have hlow_exists : ∀ u : Fin s, ∃ Pu : Finset (Finset (Fin N)),
      Pu ⊆ (lowerSausage N sz (eI u).1).filter (fun X ↦ χ X = true) ∧
        Pu.card = n.choose u.1 := fun u ↦ by
    have hmaj := (Finset.mem_filter.mp (hIL (eI u).2)).2
    have hcard_ge := choose_le_majority_filter_card (card_lowerSausage h1sum (eI u).1) hmaj
    have hu_le : u.1 ≤ ((eI u).1).1 := fin_strictMono_id_le hgI_mono u
    have hi_half : ((eI u).1).1 ≤ n / 2 := by have := (eI u).1.2; omega
    exact Finset.exists_subset_card_eq
      ((choose_le_choose_of_le_half hu_le hi_half).trans hcard_ge)
  choose P hP_sub hP_card using hlow_exists
  have hhigh_exists : ∀ v : Fin (n - t), ∃ P'v : Finset (Finset (Fin N)),
      P'v ⊆ (upperSausage N sz (eJ v.rev).1).filter (fun X ↦ χ X = true) ∧
        P'v.card = n.choose (t + 1 + v.1) := fun v ↦ by
    have hmaj := (Finset.mem_filter.mp (hJU (eJ v.rev).2)).2
    have hcard_ge := choose_le_majority_filter_card (card_upperSausage h1sum (eJ v.rev).1) hmaj
    have hv_le : v.rev.1 ≤ ((eJ v.rev).1).1 := fin_strictMono_id_le hgJ_mono v.rev
    have hj_half : ((eJ v.rev).1).1 ≤ n / 2 := by have := (eJ v.rev).1.2; omega
    have hsymm : n.choose (t + 1 + v.1) = n.choose v.rev.1 := by
      have hle_n : t + 1 + v.1 ≤ n := by have := v.2; omega
      rw [← Nat.choose_symm hle_n]; congr 1
      have := v.2; simp only [Fin.val_rev]; omega
    exact Finset.exists_subset_card_eq
      ((hsymm ▸ choose_le_choose_of_le_half hv_le hj_half).trans hcard_ge)
  choose P' hP'_sub hP'_card using hhigh_exists
  let embMid : Finset (Fin (N - 2 * ∑ i, sz i)) ↪o Finset (Fin N) :=
    (middleSausageOrderIso h2sum).symm.toOrderEmbedding.trans
      (OrderEmbedding.subtype (· ∈ middleSausage N sz))
  have hembMid_mem : ∀ W, embMid W ∈ middleSausage N sz := fun W ↦
    ((middleSausageOrderIso h2sum).symm W).2
  have hdim : (t - s + 2) * n ≤ Fintype.card (Fin (N - 2 * ∑ i, sz i)) := by
    rw [Fintype.card_fin]
    have hts : t - s + 2 = n - k + 1 := by omega
    rw [hts]
    exact Nat.le_sub_of_add_le hN
  rcases hasMonoPosetCopy_sliceTruncatedCube_of_mul_le hst hdim (χ ∘ embMid) with hblue | hred
  · exact Or.inl (hblue.of_orderEmbedding_right embMid).to_hasMonoWeakPosetCopy
  · obtain ⟨φ₀, hφ₀_red⟩ := hasMonoPosetCopy_iff.mp hred
    let φ := φ₀.trans embMid
    refine Or.inr (hasMonoWeakPosetCopy_of_sliceJoined hst htn P φ P' hP_card hP'_card
      ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · intro u₁ u₂ hlt x hx y hy
      exact lowerSausage_ssubset_lowerSausage (hgI_mono hlt)
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP_sub u₁ hx))
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP_sub u₂ hy))
    · intro u x hx Z
      exact lowerSausage_ssubset_middleSausage
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP_sub u hx)) (hembMid_mem (φ₀ Z))
    · intro Z v y hy
      exact middleSausage_ssubset_upperSausage (hembMid_mem (φ₀ Z))
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP'_sub v hy))
    · intro v₁ v₂ hlt x hx y hy
      exact upperSausage_ssubset_upperSausage (hgJ_mono (Fin.rev_lt_rev.mpr hlt))
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP'_sub v₁ hx))
        (Finset.mem_of_subset (Finset.filter_subset _ _) (hP'_sub v₂ hy))
    · exact fun u x hx ↦ (Finset.mem_filter.mp (hP_sub u hx)).2
    · exact fun Z ↦ hφ₀_red Z
    · exact fun v y hy ↦ (Finset.mem_filter.mp (hP'_sub v hy)).2

private lemma hasMonoWeakPosetCopy_bool_not_iff {P H : Type*} [Preorder P] [Preorder H]
    {χ : H → Bool} {c : Bool} :
    HasMonoWeakPosetCopy P (fun X ↦ !χ X) c ↔ HasMonoWeakPosetCopy P χ (!c) := by
  rw [hasMonoWeakPosetCopy_iff, hasMonoWeakPosetCopy_iff]
  exact ⟨fun ⟨ψ, h1, h2, h3⟩ ↦ ⟨ψ, h1, h2, fun A ↦ by cases c <;> simp_all⟩,
    fun ⟨ψ, h1, h2, h3⟩ ↦ ⟨ψ, h1, h2, fun A ↦ by cases c <;> simp_all⟩⟩

/-- Combinatorial sausage-chain Ramsey criterion: if `2 * k ≤ n`, `k + 1 ≤ n`, and
`(n - k + 1) * n + 2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N`, then every blue/red coloring
of `Finset (Fin N)` contains a blue weak copy or a red weak copy of `Finset (Fin n)`. -/
theorem isWeakPosetRamsey2_of_sausageChain {n k N : ℕ}
    (hk : 2 * k ≤ n) (hk1 : k + 1 ≤ n)
    (hN : (n - k + 1) * n + 2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N) :
    IsWeakPosetRamsey2 N (Finset (Fin n)) (Finset (Fin n)) := by
  rw [isWeakPosetRamsey2_iff]
  intro χ
  set sz : Fin (k + 1) → ℕ := fun i ↦ sausageStepSize n i.1
  let majCount (ψ : Finset (Fin N) → Bool) : ℕ :=
    ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
      (lowerSausage N sz i).card ≤
        2 * ((lowerSausage N sz i).filter fun X ↦ ψ X = true).card).card +
    ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
      (upperSausage N sz i).card ≤
        2 * ((upperSausage N sz i).filter fun X ↦ ψ X = true).card).card
  by_cases hmaj : k + 1 ≤ majCount χ
  · exact hasMonoWeakPosetCopy_of_red_majority hk hk1 hN χ hmaj
  · have hsum_ge : 2 * (k + 1) ≤ majCount χ + majCount (fun X ↦ !χ X) := by
      have hpart : ∀ S : Finset (Finset (Fin N)),
          S.card ≤ 2 * (S.filter fun X ↦ χ X = true).card ∨
            S.card ≤ 2 * (S.filter fun X ↦ (!χ X) = true).card := fun S ↦ by
        have hadd := Finset.card_filter_add_card_filter_not (s := S) (fun X ↦ χ X = true)
        have hneg : S.filter (fun X ↦ ¬ χ X = true) = S.filter (fun X ↦ (!χ X) = true) := by
          ext X; cases χ X <;> simp
        rw [hneg] at hadd; omega
      have hcover : ∀ f : Fin (k + 1) → Finset (Finset (Fin N)),
          k + 1 ≤
            ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
              (f i).card ≤ 2 * ((f i).filter fun X ↦ χ X = true).card).card +
            ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦
              (f i).card ≤ 2 * ((f i).filter fun X ↦ (!χ X) = true).card).card := fun f ↦ by
        have hunion : (Finset.univ : Finset (Fin (k + 1))) ⊆
            ((Finset.univ.filter fun i ↦
              (f i).card ≤ 2 * ((f i).filter fun X ↦ χ X = true).card) ∪
            (Finset.univ.filter fun i ↦
              (f i).card ≤ 2 * ((f i).filter fun X ↦ (!χ X) = true).card)) := fun i _ ↦ by
          rcases hpart (f i) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
        have h1 := Finset.card_le_card hunion
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact h1.trans (Finset.card_union_le _ _)
      have hL := hcover (lowerSausage N sz)
      have hU := hcover (upperSausage N sz)
      dsimp only [majCount]; omega
    have hmaj_neg : k + 1 ≤ majCount (fun X ↦ !χ X) := by omega
    change k + 1 ≤ _ at hmaj_neg
    rcases hasMonoWeakPosetCopy_of_red_majority hk hk1 hN (fun X ↦ !χ X) hmaj_neg with hb | hr
    · exact Or.inr (hasMonoWeakPosetCopy_bool_not_iff.mp hb)
    · exact Or.inl (hasMonoWeakPosetCopy_bool_not_iff.mp hr)

/-- Sausage-chain upper bound on `weakPosetRamsey2 (Finset (Fin n)) (Finset (Fin n))`. -/
theorem weakPosetRamsey2_le_of_sausageChain {n k N : ℕ}
    (hk : 2 * k ≤ n) (hk1 : k + 1 ≤ n)
    (hN : (n - k + 1) * n + 2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N) :
    weakPosetRamsey2 (Finset (Fin n)) (Finset (Fin n)) ≤ N :=
  weakPosetRamsey2_le_iff.mpr (isWeakPosetRamsey2_of_sausageChain hk hk1 hN)

/-- Concrete sausage-chain instantiation at `n = 10, k = 1, N = 112`: verifies step sizes `1`
and `5`, bottom/top sausage sizes `1` and `31`, middle size `2 ^ 100`, and `R^w(Q_10, Q_10) ≤ 112`.
-/
theorem sausageChain_ten_witness :
    let sz : Fin 2 → ℕ := fun i ↦ sausageStepSize 10 i.1
    sz 0 = 1 ∧ sz 1 = 5 ∧ (lowerSausage 112 sz 0).card = 1 ∧ (lowerSausage 112 sz 1).card = 31 ∧
      (upperSausage 112 sz 0).card = 1 ∧ (upperSausage 112 sz 1).card = 31 ∧
      (middleSausage 112 sz).card = 2 ^ 100 ∧
      weakPosetRamsey2 (Finset (Fin 10)) (Finset (Fin 10)) ≤ 112 := by
  dsimp only
  have hsz0 : sausageStepSize 10 0 = 1 := by rw [sausageStepSize_def]; decide
  have hsz1 : sausageStepSize 10 1 = 5 := by rw [sausageStepSize_def]; decide
  have hsum : ∑ i : Fin 2, sausageStepSize 10 i.1 = 6 := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hsz0, hsz1]
  have h1sum : ∑ i : Fin 2, sausageStepSize 10 i.1 ≤ 112 := by rw [hsum]; decide
  have h2sum : 2 * ∑ i : Fin 2, sausageStepSize 10 i.1 ≤ 112 := by rw [hsum]; decide
  refine ⟨hsz0, hsz1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_lowerSausage h1sum 0, Fin.val_zero, hsz0]; decide
  · rw [card_lowerSausage h1sum 1, Fin.val_one, hsz1]; decide
  · rw [card_upperSausage h1sum 0, Fin.val_zero, hsz0]; decide
  · rw [card_upperSausage h1sum 1, Fin.val_one, hsz1]; decide
  · rw [card_middleSausage h2sum, hsum]
  · refine weakPosetRamsey2_le_of_sausageChain (k := 1) (by decide) (by decide) ?_; rw [hsum]

end SausageChainRamsey

/-! ### 2. Base-$2$ Binary Entropy, Binomial Tilt Estimates, and Main Upper Bound -/

section EntropyAndMainBound

/-- Base-$2$ binary entropy function
$H(p) = -(p \log_2 p + (1 - p) \log_2(1 - p)) = \mathrm{binEntropy}(p) / \log 2$. -/
noncomputable def binEntropyBase2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

lemma binEntropyBase2_def (p : ℝ) : binEntropyBase2 p = Real.binEntropy p / Real.log 2 := by rfl

/-- Logarithmic expansion $H(p) = -(p \log_2 p + (1 - p) \log_2(1 - p))$ via `Real.logb 2`. -/
theorem binEntropyBase2_eq_neg_logb (p : ℝ) :
    binEntropyBase2 p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
  rw [binEntropyBase2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def, ← Real.log_div_log, ← Real.log_div_log]
  ring

@[simp] theorem binEntropyBase2_zero : binEntropyBase2 0 = 0 := by simp [binEntropyBase2_def]
@[simp] theorem binEntropyBase2_one : binEntropyBase2 1 = 0 := by simp [binEntropyBase2_def]
@[simp] theorem binEntropyBase2_two_inv : binEntropyBase2 2⁻¹ = 1 := by
  rw [binEntropyBase2_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

theorem binEntropyBase2_half : binEntropyBase2 (1 / 2) = 1 := by simp
@[simp] theorem binEntropyBase2_one_sub (p : ℝ) : binEntropyBase2 (1 - p) = binEntropyBase2 p := by
  simp [binEntropyBase2_def]

/-- Nonnegativity of `binEntropyBase2` on `[0, 1]`. -/
theorem binEntropyBase2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBase2 p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Global upper bound `binEntropyBase2 p ≤ 1`. -/
theorem binEntropyBase2_le_one (p : ℝ) : binEntropyBase2 p ≤ 1 :=
  (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

/-- Global continuity of `binEntropyBase2`. -/
@[fun_prop] theorem continuous_binEntropyBase2 : Continuous binEntropyBase2 := by
  rw [show binEntropyBase2 = fun p ↦ Real.binEntropy p / Real.log 2 from rfl]
  exact Real.binEntropy_continuous.div_const (Real.log 2)

/-- Strict monotonicity of `binEntropyBase2` on `[0, 1 / 2]`. -/
theorem strictMonoOn_binEntropyBase2 : StrictMonoOn binEntropyBase2 (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab; rw [binEntropyBase2_def, binEntropyBase2_def]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos (by norm_num))
  rw [one_div] at ha hb; exact Real.binEntropy_strictMonoOn ha hb hab

/-- Pointwise Gibbs tangent bound $H(p) \le 4p + \log_2(16 / 15)(1 - p)$ for `p ∈ [0, 1]`. -/
theorem binEntropyBase2_le_linear {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropyBase2 p ≤ 4 * p + Real.logb 2 (16 / 15) * (1 - p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [binEntropyBase2_zero, mul_zero, zero_add, sub_zero, mul_one]
    exact Real.logb_nonneg (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp
  have h1p : 0 < 1 - p := sub_pos.mpr hp1'
  have hdiv1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 16) hp0')
  have hdiv2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 15 / 16) h1p)
  rw [Real.log_div (by norm_num) hp0'.ne'] at hdiv1
  rw [Real.log_div (by norm_num) h1p.ne'] at hdiv2
  have hm1 : p * (Real.log (1 / 16) - Real.log p) ≤ 1 / 16 - p :=
    (mul_le_mul_of_nonneg_left hdiv1 hp0'.le).trans_eq (by field_simp)
  have hm2 : (1 - p) * (Real.log (15 / 16) - Real.log (1 - p)) ≤ 15 / 16 - (1 - p) :=
    (mul_le_mul_of_nonneg_left hdiv2 h1p.le).trans_eq (by field_simp)
  have hent : Real.binEntropy p ≤ -p * Real.log (1 / 16) - (1 - p) * Real.log (15 / 16) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; linarith
  have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
  have hlog15 : -Real.log (15 / 16 : ℝ) = Real.log (16 / 15 : ℝ) := by
    rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [binEntropyBase2_def, ← Real.log_div_log]
  apply (div_le_iff₀ hlog2).mpr
  calc Real.binEntropy p
      ≤ -p * Real.log (1 / 16) - (1 - p) * Real.log (15 / 16) := hent
    _ = 4 * p * Real.log 2 + (1 - p) * Real.log (16 / 15) := by
        rw [hlog16]; linarith [congrArg ((1 - p) * ·) hlog15]
    _ = (4 * p + Real.log (16 / 15) / Real.log 2 * (1 - p)) * Real.log 2 := by
        field_simp [hlog2.ne']

private noncomputable def binEntropyAntideriv (s : ℝ) : ℝ :=
  -(1 / 2) * s * (s * Real.log s) + (1 / 2) * (1 - s) * ((1 - s) * Real.log (1 - s)) +
    (1 / 2) * s

private lemma continuous_binEntropyAntideriv : Continuous binEntropyAntideriv :=
  (((continuous_const.mul continuous_id).mul Real.continuous_mul_log).add
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)))).add
    (continuous_const.mul continuous_id)

private lemma hasDerivAt_binEntropyAntideriv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt binEntropyAntideriv (Real.binEntropy s) s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have ha1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * y) (-(1 / 2) * 1) s :=
    (hasDerivAt_id s).const_mul (-(1 / 2 : ℝ))
  have hb1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log s + 1) s :=
    Real.hasDerivAt_mul_log hs0.ne'
  have h1m : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  have ha2 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * (1 - y)) ((1 / 2) * (0 - 1)) s :=
    h1m.const_mul (1 / 2 : ℝ)
  have hb2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      ((0 - 1) * Real.log (1 - s) + (1 - s) * ((0 - 1) / (1 - s))) s :=
    h1m.mul (h1m.log h1s)
  have hd12 : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * y * (y * Real.log y) +
      (1 / 2) * (1 - y) * ((1 - y) * Real.log (1 - y))) _ s := (ha1.mul hb1).add (ha2.mul hb2)
  refine (hd12.add ((hasDerivAt_id s).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only; field_simp [h1s]; ring

/-- Exact closed-form antiderivative of `binEntropyBase2` on `[0, 1]`. -/
theorem integral_binEntropyBase2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ s in (0 : ℝ)..x, binEntropyBase2 s =
      (-(1 / 2) * x ^ 2 * Real.logb 2 x + (1 / 2) * (1 - x) ^ 2 * Real.logb 2 (1 - x) +
        (1 / 2) * x / Real.log 2) := by
  let F : ℝ → ℝ := fun s ↦ binEntropyAntideriv s / Real.log 2
  have hcont : ContinuousOn F (Set.Icc 0 x) :=
    (continuous_binEntropyAntideriv.div_const _).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo 0 x, HasDerivAt F (binEntropyBase2 s) s := fun s hs ↦
    (hasDerivAt_binEntropyAntideriv hs.1 (hs.2.trans_le hx1)).div_const (Real.log 2)
  have hint : IntervalIntegrable binEntropyBase2 MeasureTheory.volume 0 x :=
    continuous_binEntropyBase2.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hcont hderiv hint]
  have hF0 : F 0 = 0 := by simp [F, binEntropyAntideriv]
  rw [hF0, sub_zero]
  simp only [F, binEntropyAntideriv, ← Real.log_div_log]; ring

private lemma binEntropyBase2_11_div_100_lt_half :
    binEntropyBase2 (11 / 100) < 1 / 2 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 100 : ℝ)) (by norm_num) 1
  have h2 := Real.abs_log_sub_add_sum_range_le (x := (11 / 100 : ℝ)) (by norm_num) 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 100)] at h2
  have hlog99 := (abs_le.mp h1).1
  have hlog89 := (abs_le.mp h2).1
  norm_num [Finset.sum_range_succ] at hlog99 hlog89
  have h11_eq : Real.log (11 / 100 : ℝ) = Real.log (99 / 100) - 2 * Real.log 3 := by
    rw [show (11 / 100 : ℝ) = (99 / 100) / ((3 : ℝ) ^ (2 : ℕ)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
  have hl3 := Real.log_three_lt_d9
  have hl2 := Real.log_two_gt_d9
  norm_num at hl3 hl2
  rw [binEntropyBase2_def, div_lt_iff₀ (Real.log_pos (by norm_num)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - 11 / 100 : ℝ) = 89 / 100 by norm_num, h11_eq]
  linarith

private lemma half_lt_binEntropyBase2_111_div_1000 :
    1 / 2 < binEntropyBase2 (111 / 1000) := by
  have h2 := Real.abs_log_sub_add_sum_range_le (x := (111 / 1000 : ℝ)) (by norm_num) 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 111 / 1000)] at h2
  have hlog889 := (abs_le.mp h2).2
  norm_num [Finset.sum_range_succ] at hlog889
  have hlog999 : Real.log (999 / 1000 : ℝ) ≤ -(1 / 1000 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 999 / 1000)]
  have h111_eq : Real.log (111 / 1000 : ℝ) = Real.log (999 / 1000) - 2 * Real.log 3 := by
    rw [show (111 / 1000 : ℝ) = (999 / 1000) / ((3 : ℝ) ^ (2 : ℕ)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
  have hl3 := Real.log_three_gt_d9
  have hl2 := Real.log_two_lt_d9
  norm_num at hl3 hl2
  rw [binEntropyBase2_def, lt_div_iff₀ (Real.log_pos (by norm_num)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - 111 / 1000 : ℝ) = 889 / 1000 by norm_num, h111_eq]
  linarith

private lemma log_one_sub_le_neg_sub_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact (((continuousAt_const.sub continuousAt_id).log hx1).add continuousAt_id |>.add
      ((continuous_pow 2).div_const 2).continuousAt).continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt g (-x ^ 2 / (1 - x)) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1m : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hd12 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) + y) _ x :=
      (h1m.log hx1).add (hasDerivAt_id x)
    refine (hd12.add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by field_simp [hx1]; ring)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 u)) := fun x hx ↦
    (hg_deriv x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hcont hdiff fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith [hx.2])
  have hle : g u ≤ g 0 := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hle
  linarith

/-- Variational entropy-integral constant theorem: `binEntropyBase2` satisfies the linear envelope
`H(p) ≤ 4 * p + logb 2 (16 / 15) * (1 - p)` on `[0, 1]`, and there exists a unique
`q ∈ (0, 1 / 2)` minimizing `(1 - x) + 2 * ∫ s in 0..x, binEntropyBase2 s` on `[0, 1 / 2]`,
characterized by `binEntropyBase2 q = 1 / 2` and satisfying `0.11 < q < 0.111`,
`∫ s in 0..q, binEntropyBase2 s ≤ 0.033`, and
`(1 - q) + 2 * ∫ s in 0..q, binEntropyBase2 s ≤ 0.956`. -/
theorem weakCube_entropy_integral_const :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      binEntropyBase2 p ≤ 4 * p + Real.logb 2 (16 / 15) * (1 - p)) ∧
    ∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      IsMinOn (fun x ↦ (1 - x) + 2 * ∫ s in (0 : ℝ)..x, binEntropyBase2 s)
        (Set.Icc 0 (1 / 2)) q ∧
      binEntropyBase2 q = 1 / 2 ∧
      11 / 100 < q ∧ q < 111 / 1000 ∧
      ∫ s in (0 : ℝ)..q, binEntropyBase2 s ≤ 33 / 1000 ∧
      (1 - q) + 2 * ∫ s in (0 : ℝ)..q, binEntropyBase2 s ≤ 956 / 1000 := by
  refine ⟨fun p hp ↦ binEntropyBase2_le_linear hp.1 hp.2, ?_⟩
  have h11 := binEntropyBase2_11_div_100_lt_half
  have h111 := half_lt_binEntropyBase2_111_div_1000
  obtain ⟨q, hq_sub, hHq⟩ :=
    intermediate_value_Icc (by norm_num) continuous_binEntropyBase2.continuousOn ⟨h11.le, h111.le⟩
  have hq11 : 11 / 100 < q := lt_of_le_of_ne hq_sub.1 fun heq ↦ (heq ▸ hHq ▸ h11).false
  have hq111 : q < 111 / 1000 := lt_of_le_of_ne hq_sub.2 fun heq ↦ (heq ▸ hHq ▸ h111).false
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩
  let G : ℝ → ℝ := fun x ↦ (1 - x) + 2 * ∫ s in (0 : ℝ)..x, binEntropyBase2 s
  let G_alt : ℝ → ℝ := fun x ↦ (1 - x) + 2 * (binEntropyAntideriv x / Real.log 2)
  have hG_eq : Set.EqOn G G_alt (Set.Icc 0 (1 / 2)) := fun x hx ↦ by
    dsimp only [G, G_alt, binEntropyAntideriv]
    rw [integral_binEntropyBase2 hx.1 (by linarith [hx.2]), ← Real.log_div_log, ← Real.log_div_log]
    ring
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt G_alt (-1 + 2 * binEntropyBase2 x) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * (binEntropyAntideriv y / Real.log 2))
        (2 * binEntropyBase2 x) x :=
      ((hasDerivAt_binEntropyAntideriv hx.1 (by linarith [hx.2])).div_const
        (Real.log 2)).const_mul 2
    have hd : HasDerivAt G_alt ((0 - 1) + 2 * binEntropyBase2 x) x := hd1.add hd2
    exact hd.congr_deriv (by ring)
  have hG_cont : ContinuousOn G_alt (Set.Icc 0 (1 / 2)) :=
    (continuous_const.sub continuous_id |>.add
      (continuous_const.mul (continuous_binEntropyAntideriv.div_const _))).continuousOn
  have hstrict_left : StrictAntiOn G_alt (Set.Icc 0 q) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 q)
      (hG_cont.mono (Set.Icc_subset_Icc_right hq_Ioo.2.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG_deriv x ⟨hx.1, hx.2.trans hq_Ioo.2⟩).deriv]
    have hltH := strictMonoOn_binEntropyBase2 ⟨hx.1.le, (hx.2.trans hq_Ioo.2).le⟩ hq_Icc hx.2
    linarith [hHq]
  have hstrict_right : StrictMonoOn G_alt (Set.Icc q (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q (1 / 2))
      (hG_cont.mono (Set.Icc_subset_Icc_left hq_Ioo.1.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG_deriv x ⟨hq_Ioo.1.trans hx.1, hx.2⟩).deriv]
    have hgtH := strictMonoOn_binEntropyBase2 hq_Icc ⟨(hq_Ioo.1.trans hx.1).le, hx.2.le⟩ hx.1
    linarith [hHq]
  have hmin : IsMinOn G (Set.Icc 0 (1 / 2)) q := by
    intro x hx
    change G q ≤ G x
    rw [hG_eq hq_Icc, hG_eq hx]
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · exact (hstrict_left ⟨hx.1, hlt.le⟩ ⟨hq_Ioo.1.le, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hstrict_right ⟨le_rfl, hq_Ioo.2.le⟩ ⟨hgt.le, hx.2⟩ hgt).le
  have hint_le : ∫ s in (0 : ℝ)..q, binEntropyBase2 s ≤ 33 / 1000 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbin_eq : -(q * Real.log q) = Real.log 2 / 2 + (1 - q) * Real.log (1 - q) := by
      have h := hHq
      rw [binEntropyBase2_def, div_eq_iff hlog2_pos.ne',
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at h
      dsimp only at h; linarith
    rw [integral_binEntropyBase2 hq_Ioo.1.le (by linarith [hq_Ioo.2]),
      ← Real.log_div_log, ← Real.log_div_log]
    have halg : -(1 / 2) * q ^ 2 * (Real.log q / Real.log 2) +
        1 / 2 * (1 - q) ^ 2 * (Real.log (1 - q) / Real.log 2) +
        1 / 2 * q / Real.log 2 =
        q / 4 + ((1 - q) * Real.log (1 - q) + q) / (2 * Real.log 2) := by
      field_simp [hlog2_pos.ne']; nlinarith [hbin_eq]
    rw [halg]
    have hlog1mq := log_one_sub_le_neg_sub_half_sq hq_Ioo.1.le (by linarith [hq_Ioo.2])
    have hnum_le : (1 - q) * Real.log (1 - q) + q ≤ (q ^ 2 + q ^ 3) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog1mq (by linarith [hq_Ioo.2] : 0 ≤ 1 - q)
      linarith
    have hdiv_le : ((1 - q) * Real.log (1 - q) + q) / (2 * Real.log 2) ≤
        (q ^ 2 + q ^ 3) / (4 * 0.6931471803) := by
      have hpos : 0 < q ^ 2 + q ^ 3 := by positivity [hq_Ioo.1]
      calc ((1 - q) * Real.log (1 - q) + q) / (2 * Real.log 2)
          ≤ ((q ^ 2 + q ^ 3) / 2) / (2 * Real.log 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (q ^ 2 + q ^ 3) / (4 * Real.log 2) := by ring
        _ ≤ (q ^ 2 + q ^ 3) / (4 * 0.6931471803) :=
            div_le_div_of_nonneg_left hpos.le (by norm_num) (by linarith [Real.log_two_gt_d9])
    have hq2_lt : q ^ 2 < 12321 / 1000000 := by
      calc q ^ 2 < (111 / 1000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hq111
        _ = 12321 / 1000000 := by norm_num
    have hq3_lt : q ^ 3 < 1367631 / 1000000000 := by nlinarith [hq_Ioo.1, hq111, hq2_lt]
    norm_num at hdiv_le ⊢; linarith
  have hG_bound : G q ≤ 956 / 1000 := by dsimp only [G]; linarith
  refine ⟨q, ⟨hq_Ioo, hmin, hHq, hq11, hq111, hint_le, hG_bound⟩, ?_⟩
  rintro y ⟨hy_Ioo, hy_min, -, -, -, -, -⟩
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  have hle : G_alt y ≤ G_alt q := by
    rw [← hG_eq hy_Icc, ← hG_eq hq_Icc]; exact hy_min hq_Icc
  rcases lt_trichotomy y q with hlt | rfl | hgt
  · exact (not_lt_of_ge hle
      (hstrict_left ⟨hy_Ioo.1.le, hlt.le⟩ ⟨hq_Ioo.1.le, le_rfl⟩ hlt)).elim
  · rfl
  · exact (not_lt_of_ge hle
      (hstrict_right ⟨le_rfl, hq_Ioo.2.le⟩ ⟨hgt.le, hy_Ioo.2.le⟩ hgt)).elim

/-- Elementary binomial tilt bound $\log_2 \binom{n}{i} \le 4 i + \log_2(16 / 15) (n - i)$ for all
`i ≤ n`. -/
theorem logb_two_choose_le {n i : ℕ} (hi : i ≤ n) :
    Real.logb 2 (n.choose i : ℝ) ≤ 4 * (i : ℝ) + Real.logb 2 (16 / 15) * ((n : ℝ) - (i : ℝ)) := by
  have hsum : ((1 / 16 : ℝ) + (15 / 16 : ℝ)) ^ n = 1 := by norm_num
  rw [add_pow] at hsum
  have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hterm : (1 / 16 : ℝ) ^ i * (15 / 16 : ℝ) ^ (n - i) * (n.choose i : ℝ) ≤ 1 :=
    (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hsum.le
  have hpow : (n.choose i : ℝ) ≤ (2 : ℝ) ^ (4 * i) * (16 / 15 : ℝ) ^ (n - i) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * i) * (16 / 15 : ℝ) ^ (n - i) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hterm hpos.le
    have h16 : (1 / 16 : ℝ) ^ i * (2 : ℝ) ^ (4 * i) = 1 := by rw [pow_mul]; norm_num [← mul_pow]
    have h15 : (15 / 16 : ℝ) ^ (n - i) * (16 / 15 : ℝ) ^ (n - i) = 1 := by norm_num [← mul_pow]
    calc (n.choose i : ℝ)
        = ((1 / 16 : ℝ) ^ i * (2 : ℝ) ^ (4 * i)) *
            ((15 / 16 : ℝ) ^ (n - i) * (16 / 15 : ℝ) ^ (n - i)) * (n.choose i : ℝ) := by
          rw [h16, h15, mul_one, one_mul]
      _ = (1 / 16 : ℝ) ^ i * (15 / 16 : ℝ) ^ (n - i) * (n.choose i : ℝ) *
            ((2 : ℝ) ^ (4 * i) * (16 / 15 : ℝ) ^ (n - i)) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ (4 * i) * (16 / 15 : ℝ) ^ (n - i)) := hmul
      _ = (2 : ℝ) ^ (4 * i) * (16 / 15 : ℝ) ^ (n - i) := one_mul _
  have hch_pos : (0 : ℝ) < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hch_pos hpow
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hi] at hlog
  linarith

private lemma logb_two_sixteen_div_fifteen_lt :
    Real.logb 2 (16 / 15) < 962 / 10000 := by
  rw [← Real.log_div_log]
  have hlog16 : Real.log (16 / 15 : ℝ) ≤ 1 / 15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
  have hlog_nonneg : 0 ≤ Real.log (16 / 15 : ℝ) := Real.log_nonneg (by norm_num)
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith [Real.log_two_gt_d9]

private lemma clog_two_lt_logb_add_one {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) < Real.logb 2 (M : ℝ) + 1 := by
  rcases eq_or_lt_of_le hM with rfl | h1M
  · simp
  · set c := Nat.clog 2 M
    have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) h1M
    have hlow : 2 ^ (c - 1) < M := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) h1M
    have hcast : ((2 : ℝ) ^ (c - 1)) < (M : ℝ) := by exact_mod_cast hlow
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hc_pos, Nat.cast_one] at hlog
    linarith

private lemma two_mul_sum_range_id (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Explicit quadratic-linear upper bound on `2 * ∑ i : Fin (k + 1), sausageStepSize n i.1` for
`k ≤ n`. -/
theorem two_mul_sum_sausageStepSize_le {n k : ℕ} (hk : k ≤ n) :
    (2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 : ℝ) ≤
      (39038 / 10000 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) +
        (1924 / 10000 : ℝ) * ((k : ℝ) + 1) * (n : ℝ) + 4 * ((k : ℝ) + 1) := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (sausageStepSize n i : ℝ) ≤
        (39038 / 10000 : ℝ) * (i : ℝ) + ((962 / 10000 : ℝ) * (n : ℝ) + 2) := by
    intro i hi
    have hin : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
    have h1 : (sausageStepSize n i : ℝ) < Real.logb 2 (n.choose i : ℝ) + 2 := by
      rw [sausageStepSize_def, Nat.cast_add, Nat.cast_one]
      linarith [clog_two_lt_logb_add_one (Nat.choose_pos hin)]
    have h3 : Real.logb 2 (16 / 15) * ((n : ℝ) - (i : ℝ)) ≤
        (962 / 10000 : ℝ) * ((n : ℝ) - (i : ℝ)) :=
      mul_le_mul_of_nonneg_right logb_two_sixteen_div_fifteen_lt.le
        (sub_nonneg.mpr (Nat.cast_le.mpr hin))
    linarith [logb_two_choose_le hin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ sausageStepSize n i) (k + 1), Nat.cast_sum]
  have hsum_le := Finset.sum_le_sum hterm
  have heval : 2 * ∑ i ∈ Finset.range (k + 1),
      ((39038 / 10000 : ℝ) * (i : ℝ) + ((962 / 10000 : ℝ) * (n : ℝ) + 2)) =
      (39038 / 10000 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) +
        (1924 / 10000 : ℝ) * ((k : ℝ) + 1) * (n : ℝ) + 4 * ((k : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hid := two_mul_sum_range_id (k + 1)
    push_cast at hid ⊢
    linarith
  linarith

private lemma sausageChain_total_le_floor_of_ge {n : ℕ} (hn : 2000 ≤ n) :
    (n - n / 10 + 1) * n + 2 * ∑ i : Fin (n / 10 + 1), sausageStepSize n i.1 ≤
      ⌊(96 / 100 : ℝ) * (n : ℝ) ^ 2⌋₊ := by
  set k := n / 10
  have hk_le : k ≤ n := Nat.div_le_self n 10
  have hk_up : (k : ℝ) ≤ (n : ℝ) / 10 := by
    have : (10 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 10
    linarith
  have hk_lo : (n : ℝ) / 10 - 9 / 10 ≤ (k : ℝ) := by
    have : (n : ℝ) ≤ 10 * (k : ℝ) + 9 := by exact_mod_cast (by omega : n ≤ 10 * k + 9)
    linarith
  have hn_cast : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (((n - k + 1) * n : ℕ) : ℝ) ≤
      (9 / 10 : ℝ) * (n : ℝ) ^ 2 + (19 / 10 : ℝ) * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_one]; nlinarith
  have h2 := two_mul_sum_sausageStepSize_le hk_le
  have hquad : (39038 / 10000 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ≤
      (39038 / 10000 : ℝ) * ((n : ℝ) / 10) * ((n : ℝ) / 10 + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlin : (1924 / 10000 : ℝ) * ((k : ℝ) + 1) * (n : ℝ) ≤
      (1924 / 10000 : ℝ) * ((n : ℝ) / 10 + 1) * (n : ℝ) := by nlinarith
  let M : ℕ := (n - k + 1) * n + 2 * ∑ i : Fin (k + 1), sausageStepSize n i.1
  have hM_real : (M : ℝ) ≤ (96 / 100 : ℝ) * (n : ℝ) ^ 2 - 1 := by
    have hM_cast : (M : ℝ) = (((n - k + 1) * n : ℕ) : ℝ) +
        (2 * ∑ i : Fin (k + 1), sausageStepSize n i.1 : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hM_cast]; nlinarith
  exact (Nat.cast_lt.mp (hM_real.trans_lt (Nat.sub_one_lt_floor _))).le

/-- For every `n ≥ 2000`, the Boolean lattice of dimension `⌊0.96 * n ^ 2⌋₊` is binary weak
poset-Ramsey for `(Finset (Fin n), Finset (Fin n))`. -/
theorem isWeakPosetRamsey2_floor_of_ge {n : ℕ} (hn : 2000 ≤ n) :
    IsWeakPosetRamsey2 ⌊(96 / 100 : ℝ) * (n : ℝ) ^ 2⌋₊ (Finset (Fin n)) (Finset (Fin n)) :=
  isWeakPosetRamsey2_of_sausageChain (k := n / 10) (by omega) (by omega)
    (sausageChain_total_le_floor_of_ge hn)

/-- Explicit-threshold upper bound $\mathrm{R}^{\mathrm{w}}(Q_n, Q_n) \le 0.96 n^2$ for all
`n ≥ 2000`. -/
theorem weakPosetRamsey2_finset_fin_le_of_ge {n : ℕ} (hn : 2000 ≤ n) :
    (weakPosetRamsey2 (Finset (Fin n)) (Finset (Fin n)) : ℝ) ≤
      (96 / 100 : ℝ) * (n : ℝ) ^ 2 := by
  have hnat := weakPosetRamsey2_le_iff.mpr (isWeakPosetRamsey2_floor_of_ge hn)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))

/-- Explicit-threshold upper bound on `weakPosetRamseyDiag 2 (Finset (Fin n))` for all
`n ≥ 2000`. -/
theorem weakPosetRamseyDiag_two_finset_fin_le_of_ge {n : ℕ} (hn : 2000 ≤ n) :
    (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤ (96 / 100 : ℝ) * (n : ℝ) ^ 2 := by
  rw [← weakPosetRamsey2_self]
  exact weakPosetRamsey2_finset_fin_le_of_ge hn

/-- Main diagonal weak Boolean-lattice Ramsey upper bound: for sufficiently large `n`,
$\mathrm{R}^{\mathrm{w}}(Q_n, Q_n) \le 0.96 n^2$. -/
theorem weakPosetRamsey2_finset_fin_eventually_le :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (weakPosetRamsey2 (Finset (Fin n)) (Finset (Fin n)) : ℝ) ≤
        (96 / 100 : ℝ) * (n : ℝ) ^ 2 :=
  ⟨2000, fun _ hn ↦ weakPosetRamsey2_finset_fin_le_of_ge hn⟩

/-- Diagonal `weakPosetRamseyDiag 2` formulation: for sufficiently large `n`,
$\mathrm{R}^{\mathrm{w}}_2(Q_n) \le 0.96 n^2$. -/
theorem weakPosetRamseyDiag_two_finset_fin_eventually_le :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤ (96 / 100 : ℝ) * (n : ℝ) ^ 2 :=
  ⟨2000, fun _ hn ↦ weakPosetRamseyDiag_two_finset_fin_le_of_ge hn⟩

end EntropyAndMainBound

end Papers.arxiv_2402_13423
