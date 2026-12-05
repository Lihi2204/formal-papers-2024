module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.NashWelfare
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General-Instance Hall-Condition Reduction

Removes the non-degeneracy and Hall-condition assumptions (`main.tex:177-178, 316-325`) for
**Theorem 1.1** and **Theorem 1.2** of Ryoga Mahara, *A Polynomial-Time Algorithm for Fair and
Efficient Allocation with a Fixed Number of Agents* (`arXiv:2411.01810`):

* **Multiplicative dual MBB prices**: `exists_mbb_prices_of_max_prod` over any linearly ordered
  field.
* **Ore/Dulmage–Mendelsohn Hall decomposition**: `posGoods`, `hallDeficiency`,
  `hallDecomp_properties`, `isEF1_fPO_nsw_of_hallDecomp`, and `thm_main_and_nash_real`
  proving EF1, fPO, and `e^{1/e}`-NSW approximation for arbitrary real-valued additive instances
  with `0 < n`.
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Multiplicative Bellman–Ford dual MBB prices for max-product matchings -/

section DualPrices

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Product of ratios along a directed walk `u : Fin (L + 1) → Fin k`. -/
private def walkRatioProd {k L : ℕ} (r : Fin k → Fin k → K) (u : Fin (L + 1) → Fin k) : K :=
  ∏ s : Fin L, r (u s.castSucc) (u s.succ)

private theorem walkRatioProd_nonneg {k L : ℕ} {r : Fin k → Fin k → K}
    (hr : ∀ a b, 0 ≤ r a b) (u : Fin (L + 1) → Fin k) : 0 ≤ walkRatioProd r u :=
  Finset.prod_nonneg fun _ _ => hr _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Splitting a walk `u : Fin (L + 1) → Fin k` at a repeated vertex `u a = u b` (`a < b`) factors
`walkRatioProd r u` into the closed inner loop `u1` (length `b - a`) and the shortened outer walk
`u2` (length `a + (L - b)`). -/
private theorem walkRatioProd_split {k L : ℕ} (r : Fin k → Fin k → K)
    (u : Fin (L + 1) → Fin k) {a b : Fin (L + 1)} (hlt : a < b) (hab : u a = u b) :
    ∃ (u1 : Fin (b.val - a.val + 1) → Fin k) (u2 : Fin (a.val + (L - b.val) + 1) → Fin k),
      u1 0 = u1 (Fin.last (b.val - a.val)) ∧
      u2 0 = u 0 ∧
      u2 (Fin.last (a.val + (L - b.val))) = u (Fin.last L) ∧
      walkRatioProd r u = walkRatioProd r u1 * walkRatioProd r u2 := by
  classical
  have ha_lt_b : a.val < b.val := hlt
  have hb_le_L : b.val ≤ L := Nat.lt_succ_iff.1 b.isLt
  let L1 := b.val - a.val
  let L2 := a.val + (L - b.val)
  let u1 : Fin (L1 + 1) → Fin k := fun s => u ⟨a.val + s.val, by omega⟩
  let u2 : Fin (L2 + 1) → Fin k := fun s =>
    if h : s.val ≤ a.val then u ⟨s.val, by omega⟩
    else u ⟨b.val + (s.val - a.val), by omega⟩
  have hu1 : u1 0 = u1 (Fin.last L1) := by
    dsimp only [u1]
    have h0 : (⟨a.val + (0 : Fin (L1 + 1)).val, by omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp)
    have h1 : (⟨a.val + (Fin.last L1).val, by omega⟩ : Fin (L + 1)) = b :=
      Fin.ext (by simp [L1]; omega)
    rw [h0, h1]
    exact hab
  have hu2_0 : u2 0 = u 0 := by
    dsimp only [u2]
    have h0 : (0 : Fin (L2 + 1)).val ≤ a.val := Nat.zero_le _
    rw [dite_eq_left h0]
    exact congrArg u (Fin.ext rfl)
  have hu2_end : u2 (Fin.last L2) = u (Fin.last L) := by
    dsimp only [u2]
    by_cases hlast : L = b.val
    · have hle : (Fin.last L2).val ≤ a.val := by simp [L2, hlast]
      rw [dite_eq_left hle]
      have h1 : (⟨(Fin.last L2).val, by omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp [L2, hlast])
      have h2 : Fin.last L = b := Fin.ext (by simp [hlast])
      rw [h1, h2]
      exact hab
    · have hnot : ¬ ((Fin.last L2).val ≤ a.val) := by simp [L2]; omega
      rw [dite_eq_right hnot]
      exact congrArg u (Fin.ext (by simp [L2]; omega))
  refine ⟨u1, u2, hu1, hu2_0, hu2_end, ?_⟩
  let mid : Finset (Fin L) := Finset.univ.filter fun s => a.val ≤ s.val ∧ s.val < b.val
  rw [walkRatioProd, ← Finset.prod_mul_prod_compl mid]
  congr 1
  · refine Finset.prod_bij
      (fun s hs => (⟨s.val - a.val, by
        have h1 := (Finset.mem_filter.1 hs).2; omega⟩ : Fin L1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := (Finset.mem_filter.1 hs₁).2
      have h2 := (Finset.mem_filter.1 hs₂).2
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨a.val + t.val, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by simp)⟩
    · intro s hs
      have h1 := (Finset.mem_filter.1 hs).2
      dsimp only [u1]
      congr 1 <;> exact congrArg u (Fin.ext (by simp; omega))
  · refine Finset.prod_bij
      (fun s hs =>
        if h : s.val < a.val then (⟨s.val, by omega⟩ : Fin L2)
        else (⟨a.val + (s.val - b.val), by
          have hnot := Finset.mem_compl.1 hs
          simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          omega⟩ : Fin L2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ hEq
      have hn1 : s₁.val < a.val ∨ b.val ≤ s₁.val := by
        have h := Finset.mem_compl.1 hs₁
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      have hn2 : s₂.val < a.val ∨ b.val ≤ s₂.val := by
        have h := Finset.mem_compl.1 hs₂
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      split_ifs at hEq with h1 h2 h2 <;>
        (have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega))
    · intro t _
      by_cases ht : t.val < a.val
      · refine ⟨⟨t.val, by omega⟩, Finset.mem_compl.2 (by simp [mid]; omega), ?_⟩
        rw [dite_eq_left ht]
      · refine ⟨⟨b.val + (t.val - a.val), by omega⟩,
          Finset.mem_compl.2 (by simp [mid]), ?_⟩
        have hnot : ¬ (b.val + (t.val - a.val) < a.val) := by omega
        rw [dite_eq_right hnot]
        exact Fin.ext (by simp; omega)
    · intro s hs
      have hns : s.val < a.val ∨ b.val ≤ s.val := by
        have h := Finset.mem_compl.1 hs
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      split_ifs with h1
      · dsimp only [u2]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hcs : s.val ≤ a.val := by omega
        have hsu : s.val + 1 ≤ a.val := by omega
        rw [dite_eq_left hcs, dite_eq_left hsu]
        rfl
      · have hsb : b.val ≤ s.val := hns.resolve_left h1
        dsimp only [u2]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hsu : ¬ (a.val + (s.val - b.val) + 1 ≤ a.val) := by omega
        rw [dite_eq_right hsu]
        by_cases hsb_eq : s.val = b.val
        · have hcs : a.val + (s.val - b.val) ≤ a.val := by omega
          rw [dite_eq_left hcs]
          have hleft : u ⟨a.val + (s.val - b.val), by omega⟩ = u s.castSucc := by
            have he1 : (⟨a.val + (s.val - b.val), by omega⟩ : Fin (L + 1)) = a :=
              Fin.ext (by simp [hsb_eq])
            have he2 : s.castSucc = b := Fin.ext (by simp [hsb_eq])
            rw [he1, he2]
            exact hab
          rw [hleft]
          congr 1
          exact congrArg u (Fin.ext (by simp; omega))
        · have hcs : ¬ (a.val + (s.val - b.val) ≤ a.val) := by omega
          rw [dite_eq_right hcs]
          congr 1 <;> exact congrArg u (Fin.ext (by simp; omega))

/-- Every closed walk in a matrix `r` whose permutation products are all `≤ 1` and whose diagonal
is `1` has walk product `≤ 1`. -/
private theorem walkRatioProd_closed_le_one {k : ℕ} {r : Fin k → Fin k → K}
    (hr_nn : ∀ a b, 0 ≤ r a b) (hr_diag : ∀ a, r a a = 1)
    (hperm : ∀ σ : Equiv.Perm (Fin k), ∏ i : Fin k, r (σ i) i ≤ 1) :
    ∀ (L : ℕ) (u : Fin (L + 1) → Fin k), u 0 = u (Fin.last L) → walkRatioProd r u ≤ 1 := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u hclosed
    rcases L with _ | L'
    · simp [walkRatioProd]
    · by_cases hinj : Function.Injective (fun s : Fin (L' + 1) => u s.castSucc)
      · -- Simple cycle: extend `u s.succ ↦ u s.castSucc` to a permutation of `Fin k`.
        have hinj_succ : Function.Injective (fun s : Fin (L' + 1) => u s.succ) := by
          intro s₁ s₂ hEq
          dsimp only at hEq
          by_cases h1 : s₁ = Fin.last L' <;> by_cases h2 : s₂ = Fin.last L'
          · exact h1.trans h2.symm
          · have h2_lt : s₂.val < L' :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 s₂.isLt) fun hv => h2 (Fin.ext hv)
            subst h1
            have h0 : u (0 : Fin (L' + 1)).castSucc =
                u (⟨s₂.val + 1, by omega⟩ : Fin (L' + 1)).castSucc :=
              hclosed.trans hEq
            have hidx := congrArg Fin.val (hinj h0)
            simp at hidx
          · have h1_lt : s₁.val < L' :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 s₁.isLt) fun hv => h1 (Fin.ext hv)
            subst h2
            have h0 : u (0 : Fin (L' + 1)).castSucc =
                u (⟨s₁.val + 1, by omega⟩ : Fin (L' + 1)).castSucc :=
              hclosed.trans hEq.symm
            have hidx := congrArg Fin.val (hinj h0)
            simp at hidx
          · have h1_lt : s₁.val < L' :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 s₁.isLt) fun hv => h1 (Fin.ext hv)
            have h2_lt : s₂.val < L' :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 s₂.isLt) fun hv => h2 (Fin.ext hv)
            have hs1 : s₁.succ = (⟨s₁.val + 1, by omega⟩ : Fin (L' + 1)).castSucc := Fin.ext rfl
            have hs2 : s₂.succ = (⟨s₂.val + 1, by omega⟩ : Fin (L' + 1)).castSucc := Fin.ext rfl
            rw [hs1, hs2] at hEq
            have hidx := congrArg Fin.val (hinj hEq)
            dsimp only at hidx
            exact Fin.ext (by omega)
        have him_eq : Finset.univ.image (fun s : Fin (L' + 1) => u s.succ) =
            Finset.univ.image (fun s : Fin (L' + 1) => u s.castSucc) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, rfl⟩
            by_cases hs : s = Fin.last L'
            · exact ⟨0, by
                rw [hs, show (Fin.last L').succ = Fin.last (L' + 1) from rfl, ← hclosed]; rfl⟩
            · have hs_lt : s.val < L' :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 s.isLt) fun hv => hs (Fin.ext hv)
              exact ⟨⟨s.val + 1, by omega⟩, rfl⟩
          · rintro ⟨s, rfl⟩
            by_cases hs : s.val = 0
            · exact ⟨Fin.last L', by
                rw [show (Fin.last L').succ = Fin.last (L' + 1) from rfl, ← hclosed,
                  show s.castSucc = 0 from Fin.ext hs]⟩
            · exact ⟨⟨s.val - 1, by omega⟩, congrArg u (Fin.ext (by simp; omega))⟩
        let S : Finset (Fin k) := Finset.univ.image fun s : Fin (L' + 1) => u s.succ
        let f : Fin k → Fin k := fun x =>
          if h : ∃ s : Fin (L' + 1), u s.succ = x then u h.choose.castSucc else x
        have hf_on : ∀ s : Fin (L' + 1), f (u s.succ) = u s.castSucc := fun s => by
          have hex : ∃ t : Fin (L' + 1), u t.succ = u s.succ := ⟨s, rfl⟩
          dsimp only [f]
          rw [dite_eq_left hex]
          exact congrArg (fun t : Fin (L' + 1) => u t.castSucc) (hinj_succ hex.choose_spec)
        have hf_off : ∀ x ∉ S, f x = x := fun x hx => by
          have hno : ¬ ∃ s : Fin (L' + 1), u s.succ = x := fun ⟨s, hs⟩ =>
            hx (Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs⟩)
          dsimp only [f]
          rw [dite_eq_right hno]
        have hf_in_S : ∀ x ∈ S, f x ∈ S := fun x hx => by
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
          rw [hf_on s,
            show S = Finset.univ.image (fun t : Fin (L' + 1) => u t.castSucc) from him_eq]
          exact Finset.mem_image.2 ⟨s, Finset.mem_univ s, rfl⟩
        have hfinj : Function.Injective f := by
          intro x y hxy
          by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
          · obtain ⟨sx, -, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨sy, -, rfl⟩ := Finset.mem_image.1 hy
            rw [hf_on sx, hf_on sy] at hxy
            exact congrArg (fun t : Fin (L' + 1) => u t.succ) (hinj hxy)
          · rw [hf_off y hy] at hxy
            exact (hy (hxy ▸ hf_in_S x hx)).elim
          · rw [hf_off x hx] at hxy
            exact (hx (hxy.symm ▸ hf_in_S y hy)).elim
          · rwa [hf_off x hx, hf_off y hy] at hxy
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
        have hprod_eq : ∏ x : Fin k, r (σ x) x = walkRatioProd r u := by
          rw [← Finset.prod_mul_prod_compl S]
          have h1 : ∏ x ∈ S, r (σ x) x = walkRatioProd r u := by
            dsimp only [S]
            rw [Finset.prod_image (fun a _ b _ h => hinj_succ h)]
            refine Finset.prod_congr rfl fun s _ => ?_
            change r (f (u s.succ)) (u s.succ) = r (u s.castSucc) (u s.succ)
            rw [hf_on s]
          have h2 : ∏ x ∈ Sᶜ, r (σ x) x = 1 := Finset.prod_eq_one fun x hx => by
            change r (f x) x = 1
            rw [hf_off x (Finset.mem_compl.1 hx), hr_diag x]
          rw [h1, h2, mul_one]
        exact hprod_eq ▸ hperm σ
      · -- Non-simple cycle: split at repeated vertex `u a = u b` (`a < b < L' + 1`).
        rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
        wlog hlt : a < b generalizing a b
        · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (not_lt.1 hlt) hab_ne.symm)
        obtain ⟨u1, u2, hu1_closed, hu2_0, hu2_end, hprod_split⟩ :=
          walkRatioProd_split r u (a := a.castSucc) (b := b.castSucc) hlt hab_eq
        have hu2_closed : u2 0 = u2 (Fin.last _) := hu2_0.trans (hclosed.trans hu2_end.symm)
        have hL1_lt : b.castSucc.val - a.castSucc.val < L' + 1 := by simp; omega
        have hL2_lt : a.castSucc.val + (L' + 1 - b.castSucc.val) < L' + 1 := by simp; omega
        rw [hprod_split]
        have hle1 := ih _ hL1_lt u1 hu1_closed
        have hle2 := ih _ hL2_lt u2 hu2_closed
        calc
          walkRatioProd r u1 * walkRatioProd r u2 ≤ 1 * 1 :=
            mul_le_mul hle1 hle2 (walkRatioProd_nonneg hr_nn u2) zero_le_one
          _ = 1 := one_mul 1

/-- Any walk can be shortened to length `< k` without decreasing `walkRatioProd`. -/
private theorem exists_short_walkRatioProd {k : ℕ} (_hk : 0 < k) {r : Fin k → Fin k → K}
    (hr_nn : ∀ a b, 0 ≤ r a b) (hr_diag : ∀ a, r a a = 1)
    (hperm : ∀ σ : Equiv.Perm (Fin k), ∏ i : Fin k, r (σ i) i ≤ 1)
    {L : ℕ} (u : Fin (L + 1) → Fin k) :
    ∃ (L' : ℕ) (u' : Fin (L' + 1) → Fin k),
      L' < k ∧ u' (Fin.last L') = u (Fin.last L) ∧ walkRatioProd r u ≤ walkRatioProd r u' := by
  classical
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases hLk : L < k
    · exact ⟨L, u, hLk, rfl, le_rfl⟩
    · have hnotinj : ¬ Function.Injective u := fun hinj => by
        have hle := Fintype.card_le_of_injective u hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
      wlog hlt : a < b generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (not_lt.1 hlt) hab_ne.symm)
      obtain ⟨u1, u2, hu1_closed, _, hu2_end, hprod_split⟩ := walkRatioProd_split r u hlt hab_eq
      have hL2_lt : a.val + (L - b.val) < L := by
        have : a.val < b.val := hlt
        have : b.val ≤ L := Nat.lt_succ_iff.1 b.isLt
        omega
      have hle1 : walkRatioProd r u1 ≤ 1 :=
        walkRatioProd_closed_le_one hr_nn hr_diag hperm _ u1 hu1_closed
      have hle_u2 : walkRatioProd r u ≤ walkRatioProd r u2 := by
        rw [hprod_split]
        calc
          walkRatioProd r u1 * walkRatioProd r u2 ≤ 1 * walkRatioProd r u2 :=
            mul_le_mul_of_nonneg_right hle1 (walkRatioProd_nonneg hr_nn u2)
          _ = walkRatioProd r u2 := one_mul _
      obtain ⟨L', u', hL', hend', hprod'⟩ := ih _ hL2_lt u2
      exact ⟨L', u', hL', hend'.trans hu2_end, hle_u2.trans hprod'⟩

/-- **Multiplicative dual MBB price theorem**: given a `k × k` nonnegative valuation matrix `v`
with positive diagonal `v i i > 0` that maximizes `∏ i, v (σ i) i` over all permutations `σ`,
there exists a positive price vector `q : Fin k → K` making the identity matching MBB
(`∀ i j, v i j / q j ≤ v i i / q i`). -/
theorem exists_mbb_prices_of_max_prod {k : ℕ} (v : Fin k → Fin k → K)
    (hv_nn : ∀ i j, 0 ≤ v i j) (hv_diag : ∀ i, 0 < v i i)
    (hmax : ∀ σ : Equiv.Perm (Fin k), ∏ i : Fin k, v (σ i) i ≤ ∏ i : Fin k, v i i) :
    ∃ q : Fin k → K, (∀ i, 0 < q i) ∧ ∀ i j : Fin k, v i j / q j ≤ v i i / q i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let r : Fin k → Fin k → K := fun i j => v i j / v i i
  have hr_nn : ∀ i j, 0 ≤ r i j := fun i j => div_nonneg (hv_nn i j) (hv_diag i).le
  have hr_diag : ∀ i, r i i = 1 := fun i => div_self (hv_diag i).ne'
  have hperm : ∀ σ : Equiv.Perm (Fin k), ∏ i : Fin k, r (σ i) i ≤ 1 := by
    intro σ
    have hdiag_pos : 0 < ∏ i : Fin k, v i i := Finset.prod_pos fun i _ => hv_diag i
    have hden_eq : ∏ i : Fin k, v (σ i) (σ i) = ∏ i : Fin k, v i i :=
      Equiv.prod_comp σ (fun i => v i i)
    calc
      ∏ i : Fin k, r (σ i) i = (∏ i : Fin k, v (σ i) i) / ∏ i : Fin k, v (σ i) (σ i) :=
        Finset.prod_div_distrib (fun i => v (σ i) i) (fun i => v (σ i) (σ i))
      _ = (∏ i : Fin k, v (σ i) i) / ∏ i : Fin k, v i i := by rw [hden_eq]
      _ ≤ (∏ i : Fin k, v i i) / ∏ i : Fin k, v i i :=
        div_le_div_of_nonneg_right (hmax σ) hdiag_pos.le
      _ = 1 := div_self hdiag_pos.ne'
  -- Multiplicative Bellman–Ford DP `dp t h` = max walk product of length `≤ t` ending at `h`.
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let dp : ℕ → Fin k → K := fun t =>
    Nat.rec (fun _ => 1)
      (fun _ prev h =>
        max (prev h) ((Finset.univ.image fun g : Fin k => r g h * prev g).max' (huniv_ne.image _)))
      t
  have hdp_ge1 : ∀ t h, (1 : K) ≤ dp t h := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih => intro h; exact (ih h).trans (le_max_left _ _)
  have hdp_mono : ∀ t h, dp t h ≤ dp (t + 1) h := fun t h => le_max_left _ _
  have hdp_step : ∀ t g h, r g h * dp t g ≤ dp (t + 1) h := fun t g h => by
    change r g h * dp t g ≤ max (dp t h) _
    exact (Finset.le_max' (Finset.univ.image fun g : Fin k => r g h * dp t g) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ g))).trans (le_max_right _ _)
  have hdp_ge_walk : ∀ (t L : ℕ) (u : Fin (L + 1) → Fin k), L ≤ t →
      walkRatioProd r u ≤ dp t (u (Fin.last L)) := by
    intro t
    induction t with
    | zero =>
      intro L u hL
      have hL0 : L = 0 := by omega
      subst hL0
      simp [walkRatioProd, dp]
    | succ t ih =>
      intro L u hL
      rcases L with _ | L'
      · simpa [walkRatioProd] using hdp_ge1 (t + 1) (u 0)
      · let u_pre : Fin (L' + 1) → Fin k := fun s => u s.castSucc
        have hsplit : walkRatioProd r u =
            r (u_pre (Fin.last L')) (u (Fin.last (L' + 1))) * walkRatioProd r u_pre := by
          simp only [walkRatioProd, Fin.prod_univ_castSucc, mul_comm]
          rfl
        rw [hsplit]
        exact (mul_le_mul_of_nonneg_left (ih L' u_pre (by omega)) (hr_nn _ _)).trans
          (hdp_step t (u_pre (Fin.last L')) (u (Fin.last (L' + 1))))
  have hdp_ach : ∀ (t : ℕ) (h : Fin k),
      ∃ (L : ℕ) (u : Fin (L + 1) → Fin k),
        L ≤ t ∧ u (Fin.last L) = h ∧ dp t h = walkRatioProd r u := by
    intro t
    induction t with
    | zero =>
      intro h
      exact ⟨0, fun _ => h, le_rfl, rfl, by simp [dp, walkRatioProd]⟩
    | succ t ih =>
      intro h
      rcases max_cases (dp t h)
          ((Finset.univ.image fun g : Fin k => r g h * dp t g).max' (huniv_ne.image _))
        with ⟨hmax_eq, _⟩ | ⟨hmax_eq, _⟩
      · obtain ⟨L, u, hLt, hend, heq⟩ := ih h
        exact ⟨L, u, Nat.le_succ_of_le hLt, hend, hmax_eq.trans heq⟩
      · obtain ⟨g, -, hg_eq⟩ := Finset.mem_image.1
          (Finset.max'_mem (Finset.univ.image fun g : Fin k => r g h * dp t g) (huniv_ne.image _))
        obtain ⟨L, u, hLt, hend, heq⟩ := ih g
        let u' : Fin (L + 1 + 1) → Fin k := Fin.snoc u h
        refine ⟨L + 1, u', Nat.succ_le_succ hLt, Fin.snoc_last (α := fun _ => Fin k) h u, ?_⟩
        rw [show dp (t + 1) h = r g h * dp t g from hmax_eq.trans hg_eq.symm, heq]
        simp only [walkRatioProd, Fin.prod_univ_castSucc, u']
        have hpre : ∏ s : Fin L, r (Fin.snoc (α := fun _ => Fin k) u h s.castSucc.castSucc)
            (Fin.snoc (α := fun _ => Fin k) u h s.castSucc.succ) =
            ∏ s : Fin L, r (u s.castSucc) (u s.succ) := by
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [Fin.snoc_castSucc, show s.castSucc.succ = s.succ.castSucc from rfl, Fin.snoc_castSucc]
        rw [hpre, show (Fin.last L).castSucc = (Fin.last L).castSucc from rfl,
          Fin.snoc_castSucc, show (Fin.last L).succ = Fin.last (L + 1) from rfl,
          Fin.snoc_last, hend, mul_comm]
  let q : Fin k → K := fun h => dp (k - 1) h
  refine ⟨q, fun h => zero_lt_one.trans_le (hdp_ge1 (k - 1) h), fun i j => ?_⟩
  have hq_pos : ∀ h, 0 < q h := fun h => zero_lt_one.trans_le (hdp_ge1 (k - 1) h)
  have hmul_le : r i j * q i ≤ q j := by
    obtain ⟨L, u, hLt, hend, heq⟩ := hdp_ach (k - 1) i
    let u_ext : Fin (L + 1 + 1) → Fin k := Fin.snoc u j
    have hext_prod : walkRatioProd r u_ext = r i j * q i := by
      dsimp only [q]
      rw [heq]
      simp only [walkRatioProd, Fin.prod_univ_castSucc, u_ext]
      have hpre : ∏ s : Fin L, r (Fin.snoc (α := fun _ => Fin k) u j s.castSucc.castSucc)
          (Fin.snoc (α := fun _ => Fin k) u j s.castSucc.succ) =
          ∏ s : Fin L, r (u s.castSucc) (u s.succ) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [Fin.snoc_castSucc, show s.castSucc.succ = s.succ.castSucc from rfl, Fin.snoc_castSucc]
      rw [hpre, Fin.snoc_castSucc, show (Fin.last L).succ = Fin.last (L + 1) from rfl,
        Fin.snoc_last, hend, mul_comm]
    obtain ⟨L', u', hL'_lt, hend', hprod'⟩ :=
      exists_short_walkRatioProd hk hr_nn hr_diag hperm u_ext
    have hend'_eq : u' (Fin.last L') = j :=
      hend'.trans (Fin.snoc_last (α := fun _ => Fin k) j u)
    calc
      r i j * q i = walkRatioProd r u_ext := hext_prod.symm
      _ ≤ walkRatioProd r u' := hprod'
      _ ≤ dp (k - 1) (u' (Fin.last L')) := hdp_ge_walk (k - 1) L' u' (by omega)
      _ = q j := by rw [hend'_eq]
  rw [div_le_div_iff₀ (hq_pos j) (hq_pos i)]
  have h1 := mul_le_mul_of_nonneg_right hmul_le (hv_diag i).le
  dsimp only [r] at h1
  have h2 : v i j / v i i * q i * v i i = v i j * q i := by
    field_simp [(hv_diag i).ne']
  linarith

end DualPrices

/-! ### General-instance Hall reduction (`thm:main`, `thm:nash` for arbitrary additive instances) -/

section GeneralReduction

variable {n m : ℕ}

/-- Goods valued positively by at least one agent. -/
@[expose] def posGoods {K : Type*} [Field K] [LinearOrder K]
    (W : AdditiveValuation n m K) : Finset (Fin m) :=
  Finset.univ.filter fun g : Fin m => ∃ i : Fin n, 0 < W.weight i g

theorem mem_posGoods {K : Type*} [Field K] [LinearOrder K]
    {W : AdditiveValuation n m K} {g : Fin m} :
    g ∈ posGoods W ↔ ∃ i : Fin n, 0 < W.weight i g := by
  simp [posGoods]

/-- Integer Hall deficiency `|S| - |Γ(S)|` of an agent subset `S ⊆ Fin n`. -/
@[expose] def hallDeficiency {K : Type*} [Field K] [LinearOrder K]
    (W : AdditiveValuation n m K) (S : Finset (Fin n)) : ℤ :=
  (S.card : ℤ) - ((valNeighborsOn W (posGoods W) S).card : ℤ)

theorem hallDeficiency_eq_sub {K : Type*} [Field K] [LinearOrder K]
    (W : AdditiveValuation n m K) (S : Finset (Fin n)) :
    hallDeficiency W S = (S.card : ℤ) - ((valNeighborsOn W (posGoods W) S).card : ℤ) :=
  rfl

/-- Restriction of `W` to a sub-instance indexed by embeddings `eN : Fin n' ↪ Fin n` and
`eM : Fin m' ↪ Fin m`. -/
@[expose] def restrictValuation {K : Type*} [Field K] [LinearOrder K] {n' m' : ℕ}
    (W : AdditiveValuation n m K) (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m) :
    AdditiveValuation n' m' K where
  weight i g := W.weight (eN i) (eM g)
  weight_nonneg i g := W.weight_nonneg (eN i) (eM g)

/-- Structural specification of a maximal Hall-deficiency decomposition `(A*, G*, f*, A_rem)` of
an arbitrary additive valuation `W : AdditiveValuation n m K`:
* `A*` maximizes `hallDeficiency W` over all `S : Finset (Fin n)`;
* `G* = valNeighborsOn W (posGoods W) A*`;
* `f*` injects `G*` into `A*` with positive weights and maximizes `∏ g ∈ G*, W.weight (f g) g`;
* On the remaining sub-instance `(Fin n \ A*, posGoods W \ G*)`, `mainAlgorithm` produces a
  complete `pEF1` + `MBB` allocation `A_rem`. -/
theorem hallDecomp_properties {K : Type*} [Field K] [LinearOrder K]
    {W : AdditiveValuation n m K} {Astar : Finset (Fin n)}
    (hmax : ∀ S : Finset (Fin n), hallDeficiency W S ≤ hallDeficiency W Astar) :
    let Mpos := posGoods W
    let Gstar := valNeighborsOn W Mpos Astar
    let Nrem := Finset.univ \ Astar
    let Mrem := Mpos \ Gstar
    -- 1. Every `T ⊆ Nrem` satisfies Hall's condition inside `Mrem`.
    (∀ T ⊆ Nrem, T.card ≤ (valNeighborsOn W Mrem T).card) ∧
    -- 2. Every `g ∈ Mrem` has some `i ∈ Nrem` with `0 < W.weight i g`.
    (∀ g ∈ Mrem, ∃ i ∈ Nrem, 0 < W.weight i g) ∧
    -- 3. Every `i ∈ Astar` has `W.weight i g = 0` for all `g ∈ Mrem`.
    (∀ i ∈ Astar, ∀ g ∈ Mrem, W.weight i g = 0) ∧
    -- 4. Dual Hall condition: there exists a positive-weight injection `f : Gstar → Astar`.
    (∃ f : {g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar},
      Function.Injective f ∧ ∀ g, 0 < W.weight (f g).1 g.1) := by
  classical
  let Mpos := posGoods W
  let Gstar := valNeighborsOn W Mpos Astar
  let Nrem := Finset.univ \ Astar
  let Mrem := Mpos \ Gstar
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hall on `(Nrem, Mrem)`
    intro T hT
    have hdisj_A : Disjoint Astar T :=
      Finset.disjoint_left.2 fun i hiA hiT => (Finset.mem_sdiff.1 (hT hiT)).2 hiA
    have hunion : valNeighborsOn W Mpos (Astar ∪ T) = Gstar ∪ valNeighborsOn W Mrem T := by
      ext g
      simp only [Finset.mem_union, mem_valNeighborsOn, Mrem, Finset.mem_sdiff]
      constructor
      · rintro ⟨hgM, i, hi, hpos⟩
        by_cases hgG : g ∈ Gstar
        · exact Or.inl hgG
        · rcases hi with hiA | hiT
          · exact (hgG (mem_valNeighborsOn.2 ⟨hgM, i, hiA, hpos⟩)).elim
          · exact Or.inr ⟨⟨hgM, hgG⟩, i, hiT, hpos⟩
      · rintro (hgG | ⟨⟨hgM, _⟩, i, hiT, hpos⟩)
        · obtain ⟨hgM, i, hiA, hpos⟩ := mem_valNeighborsOn.1 hgG
          exact ⟨hgM, i, Or.inl hiA, hpos⟩
        · exact ⟨hgM, i, Or.inr hiT, hpos⟩
    have hdisj_G : Disjoint Gstar (valNeighborsOn W Mrem T) :=
      Finset.disjoint_left.2 fun g hgG hgR =>
        (Finset.mem_sdiff.1 (mem_valNeighborsOn.1 hgR).1).2 hgG
    have hle := hmax (Astar ∪ T)
    change ((Astar ∪ T).card : ℤ) - ((valNeighborsOn W Mpos (Astar ∪ T)).card : ℤ) ≤
      (Astar.card : ℤ) - (Gstar.card : ℤ) at hle
    rw [Finset.card_union_of_disjoint hdisj_A, hunion, Finset.card_union_of_disjoint hdisj_G] at hle
    change T.card ≤ (valNeighborsOn W Mrem T).card
    omega
  · -- (2) Every `g ∈ Mrem` has a positive valuer in `Nrem`
    intro g hg
    obtain ⟨hgM, hgNotG⟩ := Finset.mem_sdiff.1 hg
    obtain ⟨i, hi_pos⟩ := (Finset.mem_filter.1 hgM).2
    refine ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, fun hiA => ?_⟩, hi_pos⟩
    exact hgNotG (mem_valNeighborsOn.2 ⟨hgM, i, hiA, hi_pos⟩)
  · -- (3) `Astar` values `Mrem` at `0`
    intro i hiA g hgR
    obtain ⟨hgM, hgNotG⟩ := Finset.mem_sdiff.1 hgR
    have hle : W.weight i g ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hgNotG (mem_valNeighborsOn.2 ⟨hgM, i, hiA, hpos⟩)
    exact le_antisymm hle (W.weight_nonneg i g)
  · -- (4) Dual Hall from `Gstar` to `Astar` via Mathlib's Hall Marriage Theorem
    let t : {g : Fin m // g ∈ Gstar} → Finset {i : Fin n // i ∈ Astar} := fun g =>
      Finset.univ.filter fun i => 0 < W.weight i.1 g.1
    suffices hhall_dual : ∀ s : Finset {g : Fin m // g ∈ Gstar}, s.card ≤ (s.biUnion t).card by
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hhall_dual
      exact ⟨f, hfinj, fun g => (Finset.mem_filter.1 (hfmem g)).2⟩
    intro s
    let H : Finset (Fin m) := s.image Subtype.val
    let B : Finset (Fin n) := (s.biUnion t).image Subtype.val
    have hH_card : H.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hB_card : B.card = (s.biUnion t).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hH_sub : H ⊆ Gstar := fun g hg => by
      obtain ⟨⟨g', hg'⟩, -, rfl⟩ := Finset.mem_image.1 hg
      exact hg'
    have hB_sub : B ⊆ Astar := fun i hi => by
      obtain ⟨⟨i', hi'⟩, -, rfl⟩ := Finset.mem_image.1 hi
      exact hi'
    have hneigh_sub : valNeighborsOn W Mpos (Astar \ B) ⊆ Gstar \ H := by
      intro g hg
      obtain ⟨hgM, i, hiAB, hpos⟩ := mem_valNeighborsOn.1 hg
      obtain ⟨hiA, hiNotB⟩ := Finset.mem_sdiff.1 hiAB
      have hgG : g ∈ Gstar := mem_valNeighborsOn.2 ⟨hgM, i, hiA, hpos⟩
      refine Finset.mem_sdiff.2 ⟨hgG, fun hgH => hiNotB ?_⟩
      obtain ⟨g', hg's, rfl⟩ := Finset.mem_image.1 hgH
      exact Finset.mem_image.2 ⟨⟨i, hiA⟩,
        Finset.mem_biUnion.2 ⟨g', hg's, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩⟩, rfl⟩
    have hle := hmax (Astar \ B)
    have hcard_AB : (Astar \ B).card = Astar.card - B.card := Finset.card_sdiff_of_subset hB_sub
    have hcard_GH : (Gstar \ H).card = Gstar.card - H.card := Finset.card_sdiff_of_subset hH_sub
    have hneigh_card : (valNeighborsOn W Mpos (Astar \ B)).card ≤ Gstar.card - H.card :=
      (Finset.card_le_card hneigh_sub).trans_eq hcard_GH
    have hH_le_G : H.card ≤ Gstar.card := Finset.card_le_card hH_sub
    have hB_le_A : B.card ≤ Astar.card := Finset.card_le_card hB_sub
    change ((Astar \ B).card : ℤ) - ((valNeighborsOn W Mpos (Astar \ B)).card : ℤ) ≤
      (Astar.card : ℤ) - (Gstar.card : ℤ) at hle
    rw [hcard_AB] at hle
    omega

/-- Given any maximal Hall-deficiency subset `A*` (`A* = ∅` when Hall holds on `posGoods W`),
a max-product positive injection `f* : G* ↪ A*`, and a `pEF1` + `MBB` allocation on
`(N \ A*, posGoods W \ G*)` with positive prices `prem`, any combined complete allocation assigning
`g ∈ G*` to `f* g ∈ A*` and `g ∈ posGoods W \ G*` to agents in `N \ A*` is `EF1`, `fPO`, and
achieves an `e^{1/e}`-approximation to maximum Nash social welfare. -/
theorem isEF1_fPO_nsw_of_hallDecomp {W : AdditiveValuation n m ℝ} (hn : 0 < n)
    {Astar : Finset (Fin n)}
    (hmax : ∀ S : Finset (Fin n), hallDeficiency W S ≤ hallDeficiency W Astar)
    (hzero_iff : (∀ S : Finset (Fin n), hallDeficiency W S ≤ 0) → Astar = ∅)
    {f : {g : Fin m // g ∈ valNeighborsOn W (posGoods W) Astar} → {i : Fin n // i ∈ Astar}}
    (hfinj : Function.Injective f)
    (hfpos : ∀ g, 0 < W.weight (f g).1 g.1)
    (hfmax : ∀ f' : {g : Fin m // g ∈ valNeighborsOn W (posGoods W) Astar} →
        {i : Fin n // i ∈ Astar},
      Function.Injective f' → (∀ g, 0 < W.weight (f' g).1 g.1) →
      ∏ g, W.weight (f' g).1 g.1 ≤ ∏ g, W.weight (f g).1 g.1)
    {Acomb : BundleAllocation n m} (hcomp : Acomb.IsComplete)
    (hG_assign : ∀ (g : {g : Fin m // g ∈ valNeighborsOn W (posGoods W) Astar}),
      g.1 ∈ Acomb.bundle (f g).1)
    (hMrem_assign : ∀ g ∈ posGoods W \ valNeighborsOn W (posGoods W) Astar,
      ∃ i ∈ Finset.univ \ Astar, g ∈ Acomb.bundle i)
    {prem : Fin m → ℝ}
    (hprem_pos : ∀ g ∈ posGoods W \ valNeighborsOn W (posGoods W) Astar, 0 < prem g)
    (hrem_mbb : ∀ i ∈ Finset.univ \ Astar, ∀ g ∈ Acomb.bundle i ∩
        (posGoods W \ valNeighborsOn W (posGoods W) Astar),
      g ∈ mbbSetOn W (posGoods W \ valNeighborsOn W (posGoods W) Astar) prem i)
    (hrem_pef1 : ∀ i ∈ Finset.univ \ Astar, ∀ j ∈ Finset.univ \ Astar,
      spending prem (Acomb.bundle i ∩ posGoods W) <
        spending prem (Acomb.bundle j ∩ posGoods W) →
      ∃ g ∈ Acomb.bundle j ∩ posGoods W,
        spending prem ((Acomb.bundle j ∩ posGoods W) \ {g}) ≤
          spending prem (Acomb.bundle i ∩ posGoods W)) :
    W.toMonotoneValuation.IsEF1 Acomb ∧
      IsFractionalParetoOptimal W Acomb ∧
      ∀ B : BundleAllocation n m, B.IsComplete →
        Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B ≤ nashSocialWelfare W Acomb := by
  classical
  let Mpos := posGoods W
  let Gstar := valNeighborsOn W Mpos Astar
  let Nrem := Finset.univ \ Astar
  let Mrem := Mpos \ Gstar
  obtain ⟨hhall_rem, hpos_rem, hzero_Astar_Mrem, _⟩ := hallDecomp_properties hmax
  -- Goods outside `Mpos` have weight `0` for every agent.
  have hzero_out : ∀ i : Fin n, ∀ g ∉ Mpos, W.weight i g = 0 := fun i g hg => by
    have hle : W.weight i g ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hg (Finset.mem_filter.2 ⟨Finset.mem_univ g, i, hpos⟩)
    exact le_antisymm hle (W.weight_nonneg i g)
  have hval_inter_Mpos : ∀ (i : Fin n) (S : Finset (Fin m)),
      W.bundleVal i S = W.bundleVal i (S ∩ Mpos) := fun i S => by
    rw [AdditiveValuation.bundleVal, AdditiveValuation.bundleVal]
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun g hg hnot => ?_
    exact hzero_out i g fun hM => hnot (Finset.mem_inter.2 ⟨hg, hM⟩)
  -- Bundles restricted to `Mpos`: `Nrem` holds only `Mrem`; `Astar` holds `≤ 1` good in `Gstar`.
  have hrem_inter_eq : ∀ i ∈ Nrem, Acomb.bundle i ∩ Mpos = Acomb.bundle i ∩ Mrem := by
    intro i hiN
    ext g
    simp only [Finset.mem_inter, Mrem, Finset.mem_sdiff]
    constructor
    · rintro ⟨hgi, hgM⟩
      refine ⟨hgi, hgM, fun hgG => ?_⟩
      have hEq := Acomb.eq_of_mem_bundle hgi (hG_assign ⟨g, hgG⟩)
      exact (Finset.mem_sdiff.1 hiN).2 (hEq ▸ (f ⟨g, hgG⟩).2)
    · rintro ⟨hgi, hgM, _⟩
      exact ⟨hgi, hgM⟩
  have hAstar_inter_sub_G : ∀ i ∈ Astar, Acomb.bundle i ∩ Mpos ⊆ Gstar := by
    intro i hiA g hg
    obtain ⟨hgi, hgM⟩ := Finset.mem_inter.1 hg
    by_contra hgNotG
    obtain ⟨j, hjN, hgj⟩ := hMrem_assign g (Finset.mem_sdiff.2 ⟨hgM, hgNotG⟩)
    have hEq := Acomb.eq_of_mem_bundle hgi hgj
    exact (Finset.mem_sdiff.1 hjN).2 (hEq ▸ hiA)
  have hAstar_inter_le1 : ∀ i ∈ Astar, (Acomb.bundle i ∩ Mpos).card ≤ 1 := by
    intro i hiA
    rw [Finset.card_le_one]
    intro g₁ hg₁ g₂ hg₂
    have hg₁G : g₁ ∈ Gstar := hAstar_inter_sub_G i hiA hg₁
    have hg₂G : g₂ ∈ Gstar := hAstar_inter_sub_G i hiA hg₂
    have he1 : i = (f ⟨g₁, hg₁G⟩).1 :=
      Acomb.eq_of_mem_bundle (Finset.mem_inter.1 hg₁).1 (hG_assign ⟨g₁, hg₁G⟩)
    have he2 : i = (f ⟨g₂, hg₂G⟩).1 :=
      Acomb.eq_of_mem_bundle (Finset.mem_inter.1 hg₂).1 (hG_assign ⟨g₂, hg₂G⟩)
    have hfEq : f ⟨g₁, hg₁G⟩ = f ⟨g₂, hg₂G⟩ := Subtype.ext (he1.symm.trans he2)
    exact congrArg Subtype.val (hfinj hfEq)
  have hAstar_bundle_eq : ∀ g : {g : Fin m // g ∈ Gstar},
      Acomb.bundle (f g).1 ∩ Mpos = {g.1} := fun g => by
    have hgM : g.1 ∈ Mpos := (mem_valNeighborsOn.1 g.2).1
    have hmem : g.1 ∈ Acomb.bundle (f g).1 ∩ Mpos := Finset.mem_inter.2 ⟨hG_assign g, hgM⟩
    have hle1 := hAstar_inter_le1 (f g).1 (f g).2
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => Finset.card_le_one.1 hle1 x hx g.1 hmem, fun hx => hx ▸ hmem⟩
  have hAstar_unmatched : ∀ i ∈ Astar, (∀ g : {g : Fin m // g ∈ Gstar}, (f g).1 ≠ i) →
      Acomb.bundle i ∩ Mpos = ∅ := by
    intro i hiA hno
    rw [Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have hgG : g ∈ Gstar := hAstar_inter_sub_G i hiA hg
    have hEq := Acomb.eq_of_mem_bundle (hG_assign ⟨g, hgG⟩) (Finset.mem_inter.1 hg).1
    exact hno ⟨g, hgG⟩ hEq
  -- Positive MBB ratios for `i ∈ Nrem` on `Mrem`.
  have hαrem_pos : ∀ i ∈ Nrem, 0 < mbbRatioOn W Mrem prem i := by
    intro i hiN
    have hcard : 1 ≤ (valNeighborsOn W Mrem {i}).card := by
      simpa using hhall_rem {i} (Finset.singleton_subset_iff.2 hiN)
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    obtain ⟨hgR, j, hj, hpos⟩ := mem_valNeighborsOn.1 hg
    rw [Finset.mem_singleton.1 hj] at hpos
    exact mbbRatioOn_pos hgR hpos (hprem_pos g hgR)
  have hrem_val_eq : ∀ i ∈ Nrem,
      W.bundleVal i (Acomb.bundle i) =
        mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle i ∩ Mpos) := by
    intro i hiN
    rw [hval_inter_Mpos i, hrem_inter_eq i hiN, AdditiveValuation.bundleVal, spending_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    exact weight_eq_mbbRatioOn_mul_price (hrem_mbb i hiN g hg)
      (hprem_pos g (Finset.mem_inter.1 hg).2)
  have hrem_val_le : ∀ i ∈ Nrem, ∀ S : Finset (Fin m), S ⊆ Mrem →
      W.bundleVal i S ≤ mbbRatioOn W Mrem prem i * spending prem S := by
    intro i hiN S hS
    rw [AdditiveValuation.bundleVal, spending_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun g hg =>
      weight_le_mbbRatioOn_mul_price (hS hg) (hprem_pos g (hS hg))
  -- PART 1: `IsEF1 Acomb`
  have hef1 : W.toMonotoneValuation.IsEF1 Acomb := by
    intro i j
    simp only [AdditiveValuation.toMonotoneValuation_val]
    by_cases hjA : j ∈ Astar
    · -- `j ∈ Astar`: holds at most 1 good of `Mpos`, so EF1 holds for ANY `i`!
      rcases (Acomb.bundle j ∩ Mpos).eq_empty_or_nonempty with hemp | hne
      · left
        rw [hval_inter_Mpos i (Acomb.bundle j), hemp]
        simpa [AdditiveValuation.bundleVal] using W.bundleVal_nonneg i (Acomb.bundle i)
      · obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.1
          (le_antisymm (hAstar_inter_le1 j hjA) (Finset.card_pos.2 hne))
        have hgj : g ∈ Acomb.bundle j :=
          (Finset.mem_inter.1 (hg_eq ▸ Finset.mem_singleton_self g)).1
        right
        refine ⟨g, hgj, ?_⟩
        rw [hval_inter_Mpos i (Acomb.bundle j \ {g})]
        have hsub0 : (Acomb.bundle j \ {g}) ∩ Mpos = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty,
            iff_false]
          rintro ⟨⟨hxj, hne⟩, hxM⟩
          have hx_in : x ∈ ({g} : Finset (Fin m)) := hg_eq ▸ Finset.mem_inter.2 ⟨hxj, hxM⟩
          exact hne (Finset.mem_singleton.1 hx_in)
        rw [hsub0]
        simpa [AdditiveValuation.bundleVal] using W.bundleVal_nonneg i (Acomb.bundle i)
    · have hjN : j ∈ Nrem := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjA⟩
      by_cases hiA : i ∈ Astar
      · -- `i ∈ Astar`, `j ∈ Nrem`: `i` values `Acomb.bundle j ∩ Mpos ⊆ Mrem` at `0`!
        left
        rw [hval_inter_Mpos i (Acomb.bundle j), hrem_inter_eq j hjN]
        have h0 : W.bundleVal i (Acomb.bundle j ∩ Mrem) = 0 :=
          Finset.sum_eq_zero fun g hg => hzero_Astar_Mrem i hiA g (Finset.mem_inter.1 hg).2
        rw [h0]
        exact W.bundleVal_nonneg i (Acomb.bundle i)
      · -- Both `i, j ∈ Nrem`: follows from `hrem_pef1` and MBB on `Mrem`!
        have hiN : i ∈ Nrem := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiA⟩
        by_cases hlt : W.bundleVal i (Acomb.bundle i) < W.bundleVal i (Acomb.bundle j)
        · right
          have hplt : spending prem (Acomb.bundle i ∩ Mpos) <
              spending prem (Acomb.bundle j ∩ Mpos) := by
            have hmul : mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle i ∩ Mpos) <
                mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle j ∩ Mpos) := by
              calc
                mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle i ∩ Mpos)
                    = W.bundleVal i (Acomb.bundle i) := (hrem_val_eq i hiN).symm
                _ < W.bundleVal i (Acomb.bundle j) := hlt
                _ = W.bundleVal i (Acomb.bundle j ∩ Mrem) := by
                  rw [hval_inter_Mpos i (Acomb.bundle j), hrem_inter_eq j hjN]
                _ ≤ mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle j ∩ Mrem) :=
                  hrem_val_le i hiN _ Finset.inter_subset_right
                _ = mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle j ∩ Mpos) := by
                  rw [hrem_inter_eq j hjN]
            exact lt_of_mul_lt_mul_left hmul (hαrem_pos i hiN).le
          obtain ⟨g, hgjM, hple⟩ := hrem_pef1 i hiN j hjN hplt
          refine ⟨g, (Finset.mem_inter.1 hgjM).1, ?_⟩
          have hsub : (Acomb.bundle j \ {g}) ∩ Mpos = (Acomb.bundle j ∩ Mpos) \ {g} := by
            ext x; simp [Finset.mem_inter, Finset.mem_sdiff]; tauto
          calc
            W.bundleVal i (Acomb.bundle j \ {g})
                = W.bundleVal i ((Acomb.bundle j ∩ Mpos) \ {g}) := by
              rw [hval_inter_Mpos i, hsub]
            _ ≤ mbbRatioOn W Mrem prem i * spending prem ((Acomb.bundle j ∩ Mpos) \ {g}) := by
              refine hrem_val_le i hiN _ (Finset.sdiff_subset.trans ?_)
              rw [hrem_inter_eq j hjN]
              exact Finset.inter_subset_right
            _ ≤ mbbRatioOn W Mrem prem i * spending prem (Acomb.bundle i ∩ Mpos) :=
              mul_le_mul_of_nonneg_left hple (hαrem_pos i hiN).le
            _ = W.bundleVal i (Acomb.bundle i) := (hrem_val_eq i hiN).symm
        · exact Or.inl (not_lt.1 hlt)
  -- PART 2: `IsFractionalParetoOptimal W Acomb` via global positive MBB prices `pall` on `Mpos`
  -- and multipliers `α : Fin n → ℝ` (`0 < α i`).
  have hfpo : IsFractionalParetoOptimal W Acomb := by
    -- Build dual MBB prices `q : Fin Gstar.card → ℝ` on `Gstar` (`exists_mbb_prices_of_max_prod`).
    let eG : Fin Gstar.card ≃ {g : Fin m // g ∈ Gstar} :=
      (Gstar.orderIsoOfFin rfl).toEquiv.trans
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let vG : Fin Gstar.card → Fin Gstar.card → ℝ :=
      fun a b => W.weight (f (eG a)).1 (eG b).1
    have hvG_nn : ∀ a b, 0 ≤ vG a b := fun a b => W.weight_nonneg _ _
    have hvG_diag : ∀ a, 0 < vG a a := fun a => hfpos (eG a)
    have hvG_max : ∀ σ : Equiv.Perm (Fin Gstar.card),
        ∏ a : Fin Gstar.card, vG (σ a) a ≤ ∏ a : Fin Gstar.card, vG a a := by
      intro σ
      by_cases hall : ∀ a : Fin Gstar.card, 0 < vG (σ a) a
      · let f' : {g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar} :=
          fun g => f (eG (σ (eG.symm g)))
        have hf'inj : Function.Injective f' :=
          hfinj.comp (eG.injective.comp (σ.injective.comp eG.symm.injective))
        have hf'pos : ∀ g, 0 < W.weight (f' g).1 g.1 := fun g => by
          simpa [f', vG] using hall (eG.symm g)
        have hle := hfmax f' hf'inj hf'pos
        have hL : ∏ g : {g : Fin m // g ∈ Gstar}, W.weight (f' g).1 g.1 =
            ∏ a : Fin Gstar.card, vG (σ a) a := by
          rw [← Equiv.prod_comp eG]
          refine Finset.prod_congr rfl fun a _ => by simp [f', vG]
        have hR : ∏ g : {g : Fin m // g ∈ Gstar}, W.weight (f g).1 g.1 =
            ∏ a : Fin Gstar.card, vG a a := by
          rw [← Equiv.prod_comp eG]
        linarith
      · push Not at hall
        obtain ⟨a₀, ha₀⟩ := hall
        have h0 : vG (σ a₀) a₀ = 0 := le_antisymm ha₀ (hvG_nn _ _)
        rw [Finset.prod_eq_zero (f := fun a => vG (σ a) a) (Finset.mem_univ a₀) h0]
        exact Finset.prod_nonneg fun a _ => (hvG_diag a).le
    obtain ⟨q, hq_pos, hq_mbb⟩ := exists_mbb_prices_of_max_prod vG hvG_nn hvG_diag hvG_max
    -- Scaling constant `C > 0` so no `i ∈ Nrem` has bang-per-buck on `Gstar` exceeding `α_rem`.
    let C : ℝ := 1 + ∑ i ∈ Nrem, ∑ a : Fin Gstar.card,
      W.weight i (eG a).1 / (mbbRatioOn W Mrem prem i * q a)
    have hC_pos : 0 < C := by
      have hsum_nn : 0 ≤ ∑ i ∈ Nrem, ∑ a : Fin Gstar.card,
          W.weight i (eG a).1 / (mbbRatioOn W Mrem prem i * q a) :=
        Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun a _ =>
          div_nonneg (W.weight_nonneg _ _) (mul_pos (hαrem_pos i hi) (hq_pos a)).le
      linarith
    have hC_ge : ∀ i ∈ Nrem, ∀ a : Fin Gstar.card,
        W.weight i (eG a).1 / (mbbRatioOn W Mrem prem i * q a) ≤ C := fun i hi a => by
      have hterm_nn : ∀ x ∈ Nrem, ∀ b : Fin Gstar.card,
          0 ≤ W.weight x (eG b).1 / (mbbRatioOn W Mrem prem x * q b) := fun x hx b =>
        div_nonneg (W.weight_nonneg _ _) (mul_pos (hαrem_pos x hx) (hq_pos b)).le
      have h1 : W.weight i (eG a).1 / (mbbRatioOn W Mrem prem i * q a) ≤
          ∑ b : Fin Gstar.card, W.weight i (eG b).1 / (mbbRatioOn W Mrem prem i * q b) :=
        Finset.single_le_sum (fun b _ => hterm_nn i hi b) (Finset.mem_univ a)
      have h2 : (∑ b : Fin Gstar.card, W.weight i (eG b).1 / (mbbRatioOn W Mrem prem i * q b)) ≤
          ∑ x ∈ Nrem, ∑ b : Fin Gstar.card,
            W.weight x (eG b).1 / (mbbRatioOn W Mrem prem x * q b) :=
        Finset.single_le_sum (fun x hx => Finset.sum_nonneg fun b _ => hterm_nn x hx b) hi
      linarith
    -- Define global prices `pall` (`C * q` on `Gstar`, `prem` on `Mrem`, `0` outside `Mpos`).
    let pall : Fin m → ℝ := fun g =>
      if hG : g ∈ Gstar then C * q (eG.symm ⟨g, hG⟩)
      else if g ∈ Mrem then prem g
      else 0
    have hpall_nn : ∀ g : Fin m, 0 ≤ pall g := fun g => by
      dsimp only [pall]
      split_ifs with hG hR
      · exact (mul_pos hC_pos (hq_pos _)).le
      · exact (hprem_pos g hR).le
      · exact le_rfl
    -- Define positive multipliers `α : Fin n → ℝ`.
    let α : Fin n → ℝ := fun i =>
      if i ∈ Nrem then mbbRatioOn W Mrem prem i
      else if hmatch : ∃ g : {g : Fin m // g ∈ Gstar}, (f g).1 = i then
        W.weight i hmatch.choose.1 / (C * q (eG.symm hmatch.choose))
      else
        1 + ∑ a : Fin Gstar.card, W.weight i (eG a).1 / (C * q a)
    have hα_pos : ∀ i : Fin n, 0 < α i := fun i => by
      dsimp only [α]
      split_ifs with hiN hmatch
      · exact hαrem_pos i hiN
      · have hpos : 0 < W.weight i hmatch.choose.1 := by
          have h := hfpos hmatch.choose
          rwa [hmatch.choose_spec] at h
        exact div_pos hpos (mul_pos hC_pos (hq_pos _))
      · have hsum_nn : 0 ≤ ∑ a : Fin Gstar.card, W.weight i (eG a).1 / (C * q a) :=
          Finset.sum_nonneg fun a _ =>
            div_nonneg (W.weight_nonneg _ _) (mul_pos hC_pos (hq_pos a)).le
        linarith
    -- Upper bound: `W.weight i g ≤ α i * pall g` for ALL `i, g`.
    have hupper : ∀ (i : Fin n) (g : Fin m), W.weight i g ≤ α i * pall g := by
      intro i g
      by_cases hgG : g ∈ Gstar
      · have hp_g : pall g = C * q (eG.symm ⟨g, hgG⟩) := by
          dsimp only [pall]; rw [dite_eq_left hgG]
        rw [hp_g]
        dsimp only [α]
        split_ifs with hiN hmatch
        · have h1 := hC_ge i hiN (eG.symm ⟨g, hgG⟩)
          have hden_pos : 0 < mbbRatioOn W Mrem prem i * q (eG.symm ⟨g, hgG⟩) :=
            mul_pos (hαrem_pos i hiN) (hq_pos _)
          have h2 := (div_le_iff₀ hden_pos).1 h1
          have heG_eq : (eG (eG.symm ⟨g, hgG⟩)).1 = g := by simp
          rw [heG_eq] at h2
          linarith
        · set g₀ := hmatch.choose
          have hg₀_eq : (f g₀).1 = i := hmatch.choose_spec
          have hmbb := hq_mbb (eG.symm g₀) (eG.symm ⟨g, hgG⟩)
          simp only [vG, Equiv.apply_symm_apply, hg₀_eq] at hmbb
          have hq0 := hq_pos (eG.symm g₀)
          have hqg := hq_pos (eG.symm ⟨g, hgG⟩)
          have hmul : W.weight i g ≤
              (W.weight i g₀.1 / q (eG.symm g₀)) * q (eG.symm ⟨g, hgG⟩) :=
            (div_le_iff₀ hqg).1 hmbb
          have hcancel : W.weight i g₀.1 / (C * q (eG.symm g₀)) * (C * q (eG.symm ⟨g, hgG⟩)) =
              (W.weight i g₀.1 / q (eG.symm g₀)) * q (eG.symm ⟨g, hgG⟩) := by
            field_simp [hC_pos.ne', hq0.ne']
          linarith
        · have hterm_le : W.weight i g / (C * q (eG.symm ⟨g, hgG⟩)) ≤
              1 + ∑ a : Fin Gstar.card, W.weight i (eG a).1 / (C * q a) := by
            have h1 : W.weight i (eG (eG.symm ⟨g, hgG⟩)).1 / (C * q (eG.symm ⟨g, hgG⟩)) ≤
                ∑ a : Fin Gstar.card, W.weight i (eG a).1 / (C * q a) :=
              Finset.single_le_sum
                (f := fun a : Fin Gstar.card => W.weight i (eG a).1 / (C * q a))
                (fun a _ => div_nonneg (W.weight_nonneg _ _) (mul_pos hC_pos (hq_pos a)).le)
                (Finset.mem_univ (eG.symm ⟨g, hgG⟩))
            simp only [Equiv.apply_symm_apply] at h1
            linarith
          exact (div_le_iff₀ (mul_pos hC_pos (hq_pos _))).1 hterm_le
      · by_cases hgR : g ∈ Mrem
        · have hp_g : pall g = prem g := by
            dsimp only [pall]; rw [dite_eq_right hgG, ite_eq_left hgR]
          rw [hp_g]
          by_cases hiN : i ∈ Nrem
          · have hα_i : α i = mbbRatioOn W Mrem prem i := by
              dsimp only [α]; rw [ite_eq_left hiN]
            rw [hα_i]
            exact weight_le_mbbRatioOn_mul_price hgR (hprem_pos g hgR)
          · have hiA : i ∈ Astar := by
              by_contra hnotA
              exact hiN (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hnotA⟩)
            rw [hzero_Astar_Mrem i hiA g hgR]
            exact mul_nonneg (hα_pos i).le (hprem_pos g hgR).le
        · have hgNotM : g ∉ Mpos := fun hM => hgR (Finset.mem_sdiff.2 ⟨hM, hgG⟩)
          have hp_g : pall g = 0 := by
            dsimp only [pall]; rw [dite_eq_right hgG, ite_eq_right hgR]
          rw [hp_g, mul_zero, hzero_out i g hgNotM]
    -- Tightness on allocated bundles: `W.bundleVal i (Acomb.bundle i) = α i * p(Acomb.bundle i)`.
    have htight : ∀ i : Fin n,
        W.bundleVal i (Acomb.bundle i) = α i * spending pall (Acomb.bundle i) := by
      intro i
      have hsp_Mpos : spending pall (Acomb.bundle i) = spending pall (Acomb.bundle i ∩ Mpos) := by
        rw [spending_eq_sum, spending_eq_sum]
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun g hg hnot => ?_
        have hgNotM : g ∉ Mpos := fun hM => hnot (Finset.mem_inter.2 ⟨hg, hM⟩)
        have hgNotG : g ∉ Gstar := fun hG => hgNotM (mem_valNeighborsOn.1 hG).1
        have hgNotR : g ∉ Mrem := fun hR => hgNotM (Finset.mem_sdiff.1 hR).1
        dsimp only [pall]
        rw [dite_eq_right hgNotG, ite_eq_right hgNotR]
      rw [hsp_Mpos]
      by_cases hiN : i ∈ Nrem
      · have hα_i : α i = mbbRatioOn W Mrem prem i := by dsimp only [α]; rw [ite_eq_left hiN]
        rw [hrem_val_eq i hiN, hα_i]
        congr 1
        rw [hrem_inter_eq i hiN]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hgR : g ∈ Mrem := (Finset.mem_inter.1 hg).2
        have hgNotG : g ∉ Gstar := (Finset.mem_sdiff.1 hgR).2
        dsimp only [pall]
        rw [dite_eq_right hgNotG, ite_eq_left hgR]
      · have hiA : i ∈ Astar := by
          by_contra hnotA
          exact hiN (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hnotA⟩)
        by_cases hmatch : ∃ g : {g : Fin m // g ∈ Gstar}, (f g).1 = i
        · set g₀ := hmatch.choose
          have hg₀_eq : (f g₀).1 = i := hmatch.choose_spec
          have hbun : Acomb.bundle i ∩ Mpos = {g₀.1} := hg₀_eq ▸ hAstar_bundle_eq g₀
          have hα_i : α i = W.weight i g₀.1 / (C * q (eG.symm g₀)) := by
            dsimp only [α]
            rw [ite_eq_right hiN, dite_eq_left hmatch]
          have hp_g₀ : pall g₀.1 = C * q (eG.symm g₀) := by
            dsimp only [pall]
            rw [dite_eq_left g₀.2]
          rw [hval_inter_Mpos i, hbun, hα_i]
          simp only [AdditiveValuation.bundleVal, spending_eq_sum, Finset.sum_singleton, hp_g₀]
          field_simp [hC_pos.ne', (hq_pos (eG.symm g₀)).ne']
        · push Not at hmatch
          have hbun : Acomb.bundle i ∩ Mpos = ∅ := hAstar_unmatched i hiA hmatch
          rw [hval_inter_Mpos i, hbun]
          simp [AdditiveValuation.bundleVal, spending_eq_sum]
    -- Conclude fPO in 15 lines!
    refine ⟨hcomp, ?_⟩
    rintro ⟨y, hy, hle, j, hlt⟩
    have hsp_le : ∀ i : Fin n, spending pall (Acomb.bundle i) ≤ ∑ g : Fin m, y i g * pall g := by
      intro i
      have h1 : α i * spending pall (Acomb.bundle i) ≤ α i * ∑ g : Fin m, y i g * pall g := by
        calc
          α i * spending pall (Acomb.bundle i) = W.bundleVal i (Acomb.bundle i) := (htight i).symm
          _ ≤ fracVal W y i := hle i
          _ = ∑ g : Fin m, y i g * W.weight i g := rfl
          _ ≤ ∑ g : Fin m, y i g * (α i * pall g) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hupper i g) (hy.1 i g)
          _ = α i * ∑ g : Fin m, y i g * pall g := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      exact le_of_mul_le_mul_left h1 (hα_pos i)
    have hsp_lt : spending pall (Acomb.bundle j) < ∑ g : Fin m, y j g * pall g := by
      have h1 : α j * spending pall (Acomb.bundle j) < α j * ∑ g : Fin m, y j g * pall g := by
        calc
          α j * spending pall (Acomb.bundle j) = W.bundleVal j (Acomb.bundle j) := (htight j).symm
          _ < fracVal W y j := hlt
          _ = ∑ g : Fin m, y j g * W.weight j g := rfl
          _ ≤ ∑ g : Fin m, y j g * (α j * pall g) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hupper j g) (hy.1 j g)
          _ = α j * ∑ g : Fin m, y j g * pall g := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      exact lt_of_mul_lt_mul_left h1 (hα_pos j).le
    have hsum_lhs : ∑ i : Fin n, spending pall (Acomb.bundle i) = ∑ g : Fin m, pall g := by
      simp only [spending_eq_sum]
      rw [← Finset.sum_biUnion (fun a _ b _ hab => Acomb.pairwiseDisjoint hab)]
      congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcomp g
    have hsum_rhs : ∑ i : Fin n, ∑ g : Fin m, y i g * pall g ≤ ∑ g : Fin m, pall g := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [← Finset.sum_mul]
      calc
        (∑ i : Fin n, y i g) * pall g ≤ 1 * pall g :=
          mul_le_mul_of_nonneg_right (hy.2 g) (hpall_nn g)
        _ = pall g := one_mul _
    have hstrict := Finset.sum_lt_sum (fun i _ => hsp_le i) ⟨j, Finset.mem_univ j, hsp_lt⟩
    linarith
  -- PART 3: `e^{1/e}`-approximation to Nash social welfare
  have hnsw : ∀ B : BundleAllocation n m, B.IsComplete →
      Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B ≤ nashSocialWelfare W Acomb := by
    intro B hB_comp
    by_cases hall_hall : ∀ S : Finset (Fin n), hallDeficiency W S ≤ 0
    · -- Hall's condition holds on `(Fin n, Mpos)`, so `Astar = ∅`, `Gstar = ∅`, `Nrem = univ`,
      -- `Mrem = Mpos`, and `(Acomb, prem)` is a `pEF1` MBB allocation on `Mpos`!
      have hAstar0 : Astar = ∅ := hzero_iff hall_hall
      have hGstar0 : Gstar = ∅ := by
        ext g; simp [Gstar, hAstar0, mem_valNeighborsOn]
      have hNrem_univ : Nrem = Finset.univ := by simp [Nrem, hAstar0]
      have hMrem_eq : Mrem = Mpos := by simp [Mrem, hGstar0]
      -- Construct positive prices `p_all` equal to `prem` on `Mpos` and `0` outside `Mpos`
      -- (apply `lem_id_ef1_nsw_approx` directly with `v g := if g ∈ Mpos then prem g else 0`!).
      let v : Fin m → ℝ := fun g => if g ∈ Mpos then prem g else 0
      have hv_nn : ∀ g : Fin m, 0 ≤ v g := fun g => by
        dsimp only [v]
        split_ifs with hgM
        · exact (hprem_pos g (by change g ∈ Mrem; rw [hMrem_eq]; exact hgM)).le
        · exact le_rfl
      let Wid := identicalValuation n m v hv_nn
      have hsp_v : ∀ S : Finset (Fin m), Wid.bundleVal ⟨0, hn⟩ S = spending prem (S ∩ Mpos) := by
        intro S
        simp only [Wid, AdditiveValuation.bundleVal, identicalValuation_weight, spending_eq_sum, v]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rfl
      have hef1_id : Wid.toMonotoneValuation.IsEF1 Acomb := by
        intro i j
        simp only [AdditiveValuation.toMonotoneValuation_val]
        change Wid.bundleVal ⟨0, hn⟩ (Acomb.bundle i) ≥ Wid.bundleVal ⟨0, hn⟩ (Acomb.bundle j) ∨
          ∃ g ∈ Acomb.bundle j,
            Wid.bundleVal ⟨0, hn⟩ (Acomb.bundle i) ≥ Wid.bundleVal ⟨0, hn⟩ (Acomb.bundle j \ {g})
        rw [hsp_v, hsp_v]
        by_cases hlt : spending prem (Acomb.bundle i ∩ Mpos) <
            spending prem (Acomb.bundle j ∩ Mpos)
        · right
          have hiN : i ∈ Finset.univ \ Astar := by
            change i ∈ Nrem; rw [hNrem_univ]; exact Finset.mem_univ i
          have hjN : j ∈ Finset.univ \ Astar := by
            change j ∈ Nrem; rw [hNrem_univ]; exact Finset.mem_univ j
          obtain ⟨g, hgjM, hple⟩ := hrem_pef1 i hiN j hjN hlt
          refine ⟨g, (Finset.mem_inter.1 hgjM).1, ?_⟩
          rw [hsp_v]
          have hsub : (Acomb.bundle j \ {g}) ∩ Mpos = (Acomb.bundle j ∩ Mpos) \ {g} := by
            ext x; simp [Finset.mem_inter, Finset.mem_sdiff]; tauto
          rwa [hsub]
        · exact Or.inl (not_lt.1 hlt)
      have hid := lem_id_ef1_nsw_approx hn v hv_nn hcomp hB_comp hef1_id
      have hα_pos' : ∀ i : Fin n, 0 < mbbRatioOn W Mrem prem i := fun i =>
        hαrem_pos i (hNrem_univ.symm ▸ Finset.mem_univ i)
      have hprod_α_pos : 0 < ∏ i : Fin n, mbbRatioOn W Mrem prem i :=
        Finset.prod_pos fun i _ => hα_pos' i
      have hscale_A : nashSocialWelfare W Acomb =
          (∏ i : Fin n, mbbRatioOn W Mrem prem i) ^ ((1 : ℝ) / (n : ℝ)) *
            nashSocialWelfare Wid Acomb := by
        simp only [nashSocialWelfare_eq_rpow]
        rw [← Real.mul_rpow hprod_α_pos.le
          (Finset.prod_nonneg fun i _ => Wid.bundleVal_nonneg i (Acomb.bundle i)),
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hiN : i ∈ Nrem := hNrem_univ.symm ▸ Finset.mem_univ i
        rw [hrem_val_eq i hiN, ← hsp_v (Acomb.bundle i)]
        rfl
      have hscale_B : nashSocialWelfare W B ≤
          (∏ i : Fin n, mbbRatioOn W Mrem prem i) ^ ((1 : ℝ) / (n : ℝ)) *
            nashSocialWelfare Wid B := by
        simp only [nashSocialWelfare_eq_rpow]
        rw [← Real.mul_rpow hprod_α_pos.le
          (Finset.prod_nonneg fun i _ => Wid.bundleVal_nonneg i (B.bundle i)),
          ← Finset.prod_mul_distrib]
        refine Real.rpow_le_rpow
          (Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (B.bundle i))
          (Finset.prod_le_prod₀ (fun i _ => W.bundleVal_nonneg i (B.bundle i)) fun i _ => ?_)
          (by positivity)
        have hiN : i ∈ Nrem := hNrem_univ.symm ▸ Finset.mem_univ i
        rw [hval_inter_Mpos i (B.bundle i)]
        have hsub : B.bundle i ∩ Mpos ⊆ Mrem := hMrem_eq.symm ▸ Finset.inter_subset_right
        calc
          W.bundleVal i (B.bundle i ∩ Mpos)
              ≤ mbbRatioOn W Mrem prem i * spending prem (B.bundle i ∩ Mpos) :=
            hrem_val_le i hiN _ hsub
          _ = mbbRatioOn W Mrem prem i * Wid.bundleVal i (B.bundle i) := by
            rw [← hsp_v (B.bundle i)]; rfl
      calc
        Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B
            ≤ Real.exp (-(1 / Real.exp 1)) *
                ((∏ i : Fin n, mbbRatioOn W Mrem prem i) ^ ((1 : ℝ) / (n : ℝ)) *
                  nashSocialWelfare Wid B) :=
          mul_le_mul_of_nonneg_left hscale_B (Real.exp_pos _).le
        _ = (∏ i : Fin n, mbbRatioOn W Mrem prem i) ^ ((1 : ℝ) / (n : ℝ)) *
              (Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare Wid B) := by ring
        _ ≤ (∏ i : Fin n, mbbRatioOn W Mrem prem i) ^ ((1 : ℝ) / (n : ℝ)) *
              nashSocialWelfare Wid Acomb :=
          mul_le_mul_of_nonneg_left hid (by positivity)
        _ = nashSocialWelfare W Acomb := hscale_A.symm
    · -- Hall's condition fails: `|Gstar| < |Astar|`, so EVERY complete allocation `B` gives
      -- value `0` to some agent in `Astar`, hence `nashSocialWelfare W B = 0`!
      push Not at hall_hall
      obtain ⟨S₀, hS₀⟩ := hall_hall
      have hG_lt_A : Gstar.card < Astar.card := by
        have h1 : hallDeficiency W S₀ ≤ hallDeficiency W Astar := hmax S₀
        change (0 : ℤ) < (S₀.card : ℤ) - ((valNeighborsOn W Mpos S₀).card : ℤ) at hS₀
        change (S₀.card : ℤ) - ((valNeighborsOn W Mpos S₀).card : ℤ) ≤
          (Astar.card : ℤ) - (Gstar.card : ℤ) at h1
        omega
      have hex_zero : ∃ i ∈ Astar, B.bundle i ∩ Gstar = ∅ := by
        by_contra hall_ne
        push Not at hall_ne
        have hge : ∀ i ∈ Astar, 1 ≤ (B.bundle i ∩ Gstar).card := fun i hi =>
          Finset.card_pos.2 (hall_ne i hi)
        have hsub : Astar.biUnion (fun i => B.bundle i ∩ Gstar) ⊆ Gstar :=
          Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_biUnion (fun a _ b _ hab =>
          (B.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left)] at hcard
        have hsum_ge : Astar.card ≤ ∑ i ∈ Astar, (B.bundle i ∩ Gstar).card := by
          calc
            Astar.card = ∑ _i ∈ Astar, 1 := by simp
            _ ≤ ∑ i ∈ Astar, (B.bundle i ∩ Gstar).card := Finset.sum_le_sum hge
        omega
      obtain ⟨i₀, hi₀A, hi₀_emp⟩ := hex_zero
      have hval0 : W.bundleVal i₀ (B.bundle i₀) = 0 := by
        rw [hval_inter_Mpos i₀ (B.bundle i₀)]
        refine Finset.sum_eq_zero fun g hg => ?_
        obtain ⟨hgB, hgM⟩ := Finset.mem_inter.1 hg
        have hgNotG : g ∉ Gstar := fun hgG => by
          have : g ∈ B.bundle i₀ ∩ Gstar := Finset.mem_inter.2 ⟨hgB, hgG⟩
          rw [hi₀_emp] at this
          exact Finset.notMem_empty g this
        exact hzero_Astar_Mrem i₀ hi₀A g (Finset.mem_sdiff.2 ⟨hgM, hgNotG⟩)
      have hprod0 : ∏ i : Fin n, W.bundleVal i (B.bundle i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hval0
      have hnswB0 : nashSocialWelfare W B = 0 := by
        rw [nashSocialWelfare_eq_rpow, hprod0, Real.zero_rpow]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        exact (div_pos one_pos hn_pos).ne'
      rw [hnswB0, mul_zero]
      exact nashSocialWelfare_nonneg W Acomb
  exact ⟨hef1, hfpo, hnsw⟩

/-- **Theorem 1.1 & Theorem 1.2 (general real-valued additive instances, `main.tex:125-131`)**:
for ANY real-valued additive fair division instance `W : AdditiveValuation n m ℝ` with `0 < n`
(without assuming non-degeneracy or Hall's condition), there exists a complete allocation `A` that
is simultaneously `EF1`, `fPO`, and an `e^{1/e}`-approximation to maximum Nash social welfare. -/
theorem thm_main_and_nash_real {W : AdditiveValuation n m ℝ} (hn : 0 < n) :
    ∃ A : BundleAllocation n m,
      A.IsComplete ∧
      W.toMonotoneValuation.IsEF1 A ∧
      IsFractionalParetoOptimal W A ∧
      ∀ B : BundleAllocation n m, B.IsComplete →
        Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B ≤ nashSocialWelfare W A := by
  classical
  set Mpos := posGoods W
  -- Choose `Astar` maximizing `hallDeficiency W`, preferring `∅` whenever all deficiencies `≤ 0`.
  have hex_Astar : ∃ Astar : Finset (Fin n),
      (∀ S : Finset (Fin n), hallDeficiency W S ≤ hallDeficiency W Astar) ∧
      ((∀ S : Finset (Fin n), hallDeficiency W S ≤ 0) → Astar = ∅) := by
    by_cases hall : ∀ S : Finset (Fin n), hallDeficiency W S ≤ 0
    · refine ⟨∅, fun S => ?_, fun _ => rfl⟩
      have h0 : hallDeficiency W ∅ = 0 := by
        have hv : valNeighborsOn W (posGoods W) ∅ = ∅ := by ext g; simp [mem_valNeighborsOn]
        simp [hallDeficiency, hv]
      rw [h0]
      exact hall S
    · obtain ⟨Astar, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
        (hallDeficiency W) ⟨∅, Finset.mem_univ _⟩
      exact ⟨Astar, fun S => hmax S (Finset.mem_univ S), fun h => (hall h).elim⟩
  obtain ⟨Astar, hmax, hzero_iff⟩ := hex_Astar
  set Gstar := valNeighborsOn W Mpos Astar
  set Nrem := Finset.univ \ Astar
  set Mrem := Mpos \ Gstar
  obtain ⟨hhall_rem, hpos_rem, _, hex_f⟩ := hallDecomp_properties hmax
  -- Choose max-product positive injection `f : Gstar → Astar`.
  let validF : Finset ({g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar}) :=
    Finset.univ.filter fun f => Function.Injective f ∧ ∀ g, 0 < W.weight (f g).1 g.1
  have hvalidF_ne : validF.Nonempty := by
    obtain ⟨f₀, h1, h2⟩ := hex_f
    exact ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image validF
    (fun f => ∏ g : {g : Fin m // g ∈ Gstar}, W.weight (f g).1 g.1) hvalidF_ne
  obtain ⟨hfinj, hfpos⟩ := (Finset.mem_filter.1 hf_mem).2
  -- Restrict `W` to `(Nrem, Mrem)` via order-preserving embeddings and run `mainAlgorithm`.
  let eN : Fin Nrem.card ↪ Fin n :=
    (Nrem.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)
  let eM : Fin Mrem.card ↪ Fin m :=
    (Mrem.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)
  have heN_mem : ∀ i : Fin Nrem.card, eN i ∈ Nrem := fun i => (Nrem.orderIsoOfFin rfl i).2
  have heM_mem : ∀ g : Fin Mrem.card, eM g ∈ Mrem := fun g => (Mrem.orderIsoOfFin rfl g).2
  have heN_surj : ∀ i ∈ Nrem, ∃ i' : Fin Nrem.card, eN i' = i := fun i hi =>
    ⟨(Nrem.orderIsoOfFin rfl).symm ⟨i, hi⟩, by simp [eN]⟩
  have heM_surj : ∀ g ∈ Mrem, ∃ g' : Fin Mrem.card, eM g' = g := fun g hg =>
    ⟨(Mrem.orderIsoOfFin rfl).symm ⟨g, hg⟩, by simp [eM]⟩
  let Wrem := restrictValuation W eN eM
  have hhall_Wrem : SatisfiesHallCondition Wrem := by
    intro S
    have hEq : (valNeighbors Wrem S).map eM = valNeighborsOn W Mrem (S.map eN) := by
      ext g
      simp only [Finset.mem_map, mem_valNeighbors, mem_valNeighborsOn]
      constructor
      · rintro ⟨g', ⟨i', hi', hpos⟩, rfl⟩
        exact ⟨heM_mem g', eN i', ⟨i', hi', rfl⟩, hpos⟩
      · rintro ⟨hgR, _, ⟨i', hi', rfl⟩, hpos⟩
        obtain ⟨g', rfl⟩ := heM_surj g hgR
        exact ⟨g', ⟨i', hi', hpos⟩, rfl⟩
    have hle := hhall_rem (S.map eN) fun x hx => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hx
      exact heN_mem i'
    rw [Finset.card_map, ← hEq, Finset.card_map] at hle
    exact hle
  have hvalid_Wrem : IsValidInstance Wrem := by
    refine ⟨fun g' => ?_, fun i' => hhall_Wrem.agent_has_pos_good i'⟩
    obtain ⟨i, hiN, hpos⟩ := hpos_rem (eM g') (heM_mem g')
    obtain ⟨i', rfl⟩ := heN_surj i hiN
    exact ⟨i', hpos⟩
  -- Run `mainAlgorithm Wrem` (trivial when `Nrem = ∅`, in which case `Mrem = ∅` as well).
  let resRem := mainAlgorithm Wrem
  let Arem := resRem.1
  let prem_sub := resRem.2
  -- Build combined assignment `assign : Fin m → Fin n` on all goods.
  let assign : Fin m → Fin n := fun g =>
    if hG : g ∈ Gstar then (f ⟨g, hG⟩).1
    else if hR : g ∈ Mrem then
      let g' := (Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩
      if hown : ∃ i' : Fin Nrem.card, g' ∈ Arem.bundle i' then eN hown.choose else ⟨0, hn⟩
    else ⟨0, hn⟩
  let Acomb := BundleAllocation.ofAssignment assign
  let prem : Fin m → ℝ := fun g =>
    if hR : g ∈ Mrem then prem_sub ((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩) else 1
  have hcomp_rem : ∀ g' : Fin Mrem.card, ∃ i' : Fin Nrem.card, g' ∈ Arem.bundle i' := by
    intro g'
    rcases Nat.eq_zero_or_pos Nrem.card with h0 | hNpos
    · obtain ⟨i, hiN, _⟩ := hpos_rem (eM g') (heM_mem g')
      have : 0 < Nrem.card := Finset.card_pos.2 ⟨i, hiN⟩
      omega
    · exact (thm_correctness_field hNpos hvalid_Wrem hhall_Wrem).1 g'
  have hassign_R : ∀ (g : Fin m) (hR : g ∈ Mrem),
      ∃ i' : Fin Nrem.card,
        assign g = eN i' ∧ (Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩ ∈ Arem.bundle i' := by
    intro g hR
    have hgNotG : g ∉ Gstar := (Finset.mem_sdiff.1 hR).2
    have hown := hcomp_rem ((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩)
    refine ⟨hown.choose, ?_, hown.choose_spec⟩
    dsimp only [assign]
    rw [dite_eq_right hgNotG, dite_eq_left hR, dite_eq_left hown]
  have hbun_rem : ∀ i' : Fin Nrem.card,
      Acomb.bundle (eN i') ∩ Mrem = (Arem.bundle i').map eM := by
    intro i'
    ext g
    simp only [Finset.mem_inter, Acomb, BundleAllocation.mem_ofAssignment, Finset.mem_map]
    constructor
    · rintro ⟨hEq, hgR⟩
      obtain ⟨j', hjEq, hgj⟩ := hassign_R g hgR
      have hij : j' = i' := eN.injective (hjEq.symm.trans hEq)
      subst hij
      exact ⟨(Mrem.orderIsoOfFin rfl).symm ⟨g, hgR⟩, hgj, by simp [eM]⟩
    · rintro ⟨g', hg', rfl⟩
      have hgR : eM g' ∈ Mrem := heM_mem g'
      obtain ⟨j', hjEq, hgj⟩ := hassign_R (eM g') hgR
      have hsymm : (Mrem.orderIsoOfFin rfl).symm ⟨eM g', hgR⟩ = g' :=
        (Mrem.orderIsoOfFin rfl).symm_apply_apply g'
      rw [hsymm] at hgj
      have hij : j' = i' := Arem.eq_of_mem_bundle hgj hg'
      exact ⟨hjEq.trans (congrArg eN hij), hgR⟩
  have hG_assign : ∀ g : {g : Fin m // g ∈ Gstar}, g.1 ∈ Acomb.bundle (f g).1 := fun g => by
    simp only [Acomb, BundleAllocation.mem_ofAssignment, assign]
    rw [dite_eq_left g.2]
  have hMrem_assign : ∀ g ∈ Mrem, ∃ i ∈ Nrem, g ∈ Acomb.bundle i := fun g hgR => by
    obtain ⟨i', hiEq, _⟩ := hassign_R g hgR
    exact ⟨eN i', heN_mem i', by simp [Acomb, hiEq]⟩
  have hprem_pos : ∀ g ∈ Mrem, 0 < prem g := fun g hgR => by
    rcases Nat.eq_zero_or_pos Nrem.card with h0 | hNpos
    · obtain ⟨i, hiN, _⟩ := hpos_rem g hgR
      have : 0 < Nrem.card := Finset.card_pos.2 ⟨i, hiN⟩
      omega
    · dsimp only [prem]
      rw [dite_eq_left hgR]
      exact (thm_correctness_field hNpos hvalid_Wrem hhall_Wrem).2.1 _
  have hrem_mbb : ∀ i ∈ Nrem, ∀ g ∈ Acomb.bundle i ∩ Mrem, g ∈ mbbSetOn W Mrem prem i := by
    intro i hiN g hg
    obtain ⟨i', rfl⟩ := heN_surj i hiN
    rw [hbun_rem i'] at hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    have hNpos : 0 < Nrem.card := Finset.card_pos.2 ⟨eN i', hiN⟩
    have hmbb_sub := (thm_correctness_field hNpos hvalid_Wrem hhall_Wrem).2.2.2 i' hg'
    have hbpb_eq : ∀ h' : Fin Mrem.card,
        bangPerBuck W prem (eN i') (eM h') = bangPerBuck Wrem prem_sub i' h' := fun h' => by
      simp only [bangPerBuck_eq_div, Wrem, restrictValuation, prem, dite_eq_left (heM_mem h')]
      have hsymm : (Mrem.orderIsoOfFin rfl).symm ⟨eM h', heM_mem h'⟩ = h' :=
        (Mrem.orderIsoOfFin rfl).symm_apply_apply h'
      rw [hsymm]
    have hα_eq : mbbRatioOn W Mrem prem (eN i') = mbbRatio Wrem prem_sub i' := by
      have hne : Mrem.Nonempty := ⟨eM g', heM_mem g'⟩
      apply le_antisymm
      · obtain ⟨h, hhR, hhmbb⟩ := exists_mem_mbbSetOn W hne prem (eN i')
        rw [← (mem_mbbSetOn_iff.1 hhmbb).2]
        obtain ⟨h', rfl⟩ := heM_surj h hhR
        rw [hbpb_eq h']
        exact bangPerBuck_le_mbbRatioOn Wrem prem_sub i' (Finset.mem_univ h')
      · obtain ⟨h', -, hhmbb⟩ :=
          exists_mem_mbbSetOn Wrem ⟨g', Finset.mem_univ g'⟩ prem_sub i'
        rw [mbbRatio_eq_mbbRatioOn, ← (mem_mbbSetOn_iff.1 hhmbb).2, ← hbpb_eq h']
        exact bangPerBuck_le_mbbRatioOn W prem (eN i') (heM_mem h')
    rw [mem_mbbSetOn_iff, hα_eq, hbpb_eq g']
    exact ⟨heM_mem g', (mem_mbbSetOn_iff.1 hmbb_sub).2⟩
  have hrem_pef1 : ∀ i ∈ Nrem, ∀ j ∈ Nrem,
      spending prem (Acomb.bundle i ∩ Mpos) < spending prem (Acomb.bundle j ∩ Mpos) →
      ∃ g ∈ Acomb.bundle j ∩ Mpos,
        spending prem ((Acomb.bundle j ∩ Mpos) \ {g}) ≤
          spending prem (Acomb.bundle i ∩ Mpos) := by
    intro i hiN j hjN hlt
    obtain ⟨i', rfl⟩ := heN_surj i hiN
    obtain ⟨j', rfl⟩ := heN_surj j hjN
    have hNpos : 0 < Nrem.card := Finset.card_pos.2 ⟨eN i', hiN⟩
    have hpef1_sub := (thm_correctness_field hNpos hvalid_Wrem hhall_Wrem).2.2.1
    have hinter_eq : ∀ k' : Fin Nrem.card,
        Acomb.bundle (eN k') ∩ Mpos = (Arem.bundle k').map eM := fun k' => by
      have hsub_eq : Acomb.bundle (eN k') ∩ Mpos = Acomb.bundle (eN k') ∩ Mrem := by
        ext g
        simp only [Finset.mem_inter, Mrem, Finset.mem_sdiff]
        exact ⟨fun ⟨hg, hgM⟩ => ⟨hg, hgM, fun hgG =>
          (Finset.mem_sdiff.1 (heN_mem k')).2
            ((Acomb.eq_of_mem_bundle hg (hG_assign ⟨g, hgG⟩)) ▸ (f ⟨g, hgG⟩).2)⟩,
          fun ⟨hg, hgM, _⟩ => ⟨hg, hgM⟩⟩
      rw [hsub_eq, hbun_rem k']
    have hsp_eq : ∀ S : Finset (Fin Mrem.card),
        spending prem (S.map eM) = spending prem_sub S := fun S => by
      rw [spending_eq_sum, spending_eq_sum, Finset.sum_map]
      refine Finset.sum_congr rfl fun g' _ => ?_
      dsimp only [prem]
      rw [dite_eq_left (heM_mem g')]
      have hsymm : (Mrem.orderIsoOfFin rfl).symm ⟨eM g', heM_mem g'⟩ = g' :=
        (Mrem.orderIsoOfFin rfl).symm_apply_apply g'
      rw [hsymm]
    rw [hinter_eq i', hinter_eq j', hsp_eq, hsp_eq] at hlt
    obtain ⟨g', hg', hple⟩ := hpef1_sub i' j' hlt
    refine ⟨eM g', hinter_eq j' ▸ Finset.mem_map_of_mem eM hg', ?_⟩
    rw [hinter_eq i', hinter_eq j', hsp_eq]
    have hsdiff : (Arem.bundle j').map eM \ {eM g'} = (Arem.bundle j' \ {g'}).map eM := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hne⟩
        exact ⟨a, ⟨ha, fun hEq => hne (congrArg eM hEq)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, fun hEq => hne (eM.injective hEq)⟩
    rw [hsdiff, hsp_eq]
    exact hple
  obtain ⟨hef1, hfpo, hnsw⟩ :=
    isEF1_fPO_nsw_of_hallDecomp hn hmax hzero_iff hfinj hfpos
      (fun f' h1 h2 => hf_max f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
      (BundleAllocation.isComplete_ofAssignment assign) hG_assign hMrem_assign hprem_pos
      hrem_mbb hrem_pef1
  exact ⟨Acomb, BundleAllocation.isComplete_ofAssignment assign, hef1, hfpo, hnsw⟩

end GeneralReduction

end Papers.arxiv_2411_01810

