module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Angel Lopez, "A Complete Congruence
   System for the Erdos-Straus Conjecture", arXiv:2404.01508, https://arxiv.org/abs/2404.01508.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.EgyptianFraction.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Defs
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.SolutionTypes
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2404_01508.Defs
public import Papers.arxiv_2404_01508.TypeA
public import Papers.arxiv_2404_01508.TypeB

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence Bridge, Elsholtz–Tao Parametrization, and Theorem 8 for arXiv:2404.01508

Formalization of Conjecture 1's bridge to `Nat.ErdosStrausConjecture`, mutual inverses modulo
`4 * d * n - 1`, prime examples (`66529`, `23929`, `83449`), the Elsholtz–Tao parametrization,
Theorem 8 (`polyP`, `polyQ`, `polyR`), and Remarks 1–2 from Miguel Ángel López, *A Complete
Congruence System for the Erdős–Straus Conjecture* (`arXiv:2404.01508`). Standard Lean axioms.

## Source correspondence & errata
- `main.tex`, lines 176–232 (`\label{T8}`, Remarks 1–2).
- **Line 182 (`83449`)**: claims `83449` has only two Type A / Type II solutions; it actually has
  four distinct Type A triples `(321, 65, 500694)`, `(13, 1605, 12183554)`, `(53, 394, 417245)`,
  `(17, 1229, 834490)` and four distinct sorted Type II solutions (`example_83449`,
  `example_83449_four_typeII`).
- **Theorem 8 (iii) (line 207) & proof (line 217)**: writes `p = R(x, y, t)` omitting `, z`;
  line 217 prints `(4abcd - 1)d = an + b` (typo for `(4abc - 1)d = an + b`) and omits
  `gcd(bcd, n) = 1` in Mordell's equivalence (`21 = polyR 1 3 0 1` yet
  `¬ Nat.HasErdosStrausTypeII 21`, `polyR_twenty_one_not_hasErdosStrausTypeII`).
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

/-! ### 1. Conjecture 1 Bridge, Mutual Inverses, and Concrete Examples -/

/-- `PaperConjectureOne` implies that every prime admits a Type A or Type B solution. -/
theorem paperConjectureOne_imp_hasTypeA_or_hasTypeB (h : PaperConjectureOne) {p : ℕ}
    (hp : p.Prime) : HasTypeA p ∨ HasTypeB p := by
  obtain ⟨d, n, hd, hn, hdvd | hdvd⟩ := paperConjectureOne_iff.mp h p hp
  · exact Or.inl (hasTypeA_of_dvd_add_four_mul hp.pos hd hn hdvd)
  · exact Or.inr ((hasTypeB_iff_exists_dvd hp.pos).mpr ⟨d, n, hd, hn, hdvd⟩)

/-- `PaperConjectureOne` holds iff every prime admits a Type A or Type B solution. -/
theorem paperConjectureOne_iff_hasTypeA_or_hasTypeB :
    PaperConjectureOne ↔ ∀ p : ℕ, p.Prime → HasTypeA p ∨ HasTypeB p := by
  refine ⟨fun h _ hp ↦ paperConjectureOne_imp_hasTypeA_or_hasTypeB h hp, fun h ↦ ?_⟩
  rw [paperConjectureOne_iff]; intro p hp
  rcases h p hp with hA | hB
  · obtain ⟨d, n, hd, hn, hdvd⟩ := (hasTypeA_iff_exists_dvd_of_prime hp).mp hA
    exact ⟨d, n, hd, hn, Or.inl hdvd⟩
  · obtain ⟨d, n, hd, hn, hdvd⟩ := (hasTypeB_iff_exists_dvd hp.pos).mp hB
    exact ⟨d, n, hd, hn, Or.inr hdvd⟩

/-- Under `PaperConjectureOne`, every prime `p` satisfies `Nat.HasThreeTermEgyptianRep 4 p`. -/
theorem paperConjectureOne_hasThreeTermEgyptianRep (h : PaperConjectureOne) {p : ℕ}
    (hp : p.Prime) : Nat.HasThreeTermEgyptianRep 4 p :=
  (paperConjectureOne_imp_hasTypeA_or_hasTypeB h hp).elim
    HasTypeA.hasThreeTermEgyptianRep HasTypeB.hasThreeTermEgyptianRep

/-- `PaperConjectureOne` implies `Nat.ErdosStrausConjecture`. -/
theorem paperConjectureOne_imp_erdosStrausConjecture (h : PaperConjectureOne) :
    Nat.ErdosStrausConjecture :=
  Nat.erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep.mpr
    (fun _ hp ↦ paperConjectureOne_hasThreeTermEgyptianRep h hp)

/-- For `d, n > 0`, `n` and `4 * d` are mutual multiplicative inverses modulo `4 * d * n - 1`. -/
theorem mutual_inverse_mod {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (n : ZMod (4 * d * n - 1)) * (4 * d : ZMod (4 * d * n - 1)) = 1 := by
  set M := 4 * d * n - 1
  have hM : M + 1 = 4 * d * n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  calc (n : ZMod M) * (4 * d : ZMod M) = ((4 * d * n : ℕ) : ZMod M) := by push_cast; ring
    _ = 1 := by rw [← hM]; push_cast; rw [ZMod.natCast_self, zero_add]

/-- Negated mutual-inverse relation `(-n) * (-(4 * d)) = 1` in `ZMod (4 * d * n - 1)`. -/
theorem neg_mutual_inverse_mod {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (-(n : ZMod (4 * d * n - 1))) * (-(4 * d : ZMod (4 * d * n - 1))) = 1 :=
  (neg_mul_neg _ _).trans (mutual_inverse_mod hd hn)

/-- Prime `p = 2` satisfies Conjecture 1 at `(d, n) = (1, 1)` (`HasTypeA 2 ∧ HasTypeB 2`). -/
theorem conjectureOne_at_two :
    4 * 1 * 1 - 1 ∣ 2 + 4 * 1 ∧ 4 * 1 * 1 - 1 ∣ 2 + 1 ∧ HasTypeA 2 ∧ HasTypeB 2 :=
  ⟨by decide, by decide, hasTypeA_of_dvd_add_four_mul (by decide) one_pos one_pos (by decide),
    (hasTypeB_iff_exists_dvd (by decide)).mpr ⟨1, 1, one_pos, one_pos, by decide⟩⟩

/-- Prime `p = 3` satisfies Conjecture 1 at `(d, n) = (1, 2)` (`HasTypeA 3`). -/
theorem conjectureOne_at_three : 4 * 1 * 2 - 1 ∣ 3 + 4 * 1 ∧ HasTypeA 3 :=
  ⟨by decide, hasTypeA_of_dvd_add_four_mul (by decide) one_pos (by decide : 0 < 2) (by decide)⟩

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, f => f a
  | k + 1, a, f => allPow2 k a f && allPow2 k (a + 2 ^ k) f

private lemma allPow2_iff (k a : ℕ) (f : ℕ → Bool) :
    allPow2 k a f = true ↔ ∀ x, a ≤ x → x < a + 2 ^ k → f x = true := by
  induction k generalizing a with
  | zero => simp only [allPow2, pow_zero]; exact ⟨fun h x _ _ ↦ (by omega : x = a) ▸ h,
      fun h ↦ h a le_rfl (by omega)⟩
  | succ k ih =>
      simp only [allPow2, Bool.and_eq_true, ih, pow_succ']
      exact ⟨fun ⟨hL, hR⟩ x h1 h2 ↦
          if hx : x < a + 2 ^ k then hL x h1 hx else hR x (by omega) (by omega),
        fun h ↦ ⟨fun x h1 h2 ↦ h x h1 (by omega), fun x h1 h2 ↦ h x (by omega) (by omega)⟩⟩

private def allLe (lo hi k : ℕ) (f : ℕ → Bool) : Bool := allPow2 k lo (fun x ↦ hi < x || f x)

private lemma allLe_at {lo hi k x : ℕ} {f : ℕ → Bool} (h : allLe lo hi k f = true)
    (hk : hi < lo + 2 ^ k) (h1 : lo ≤ x) (h2 : x ≤ hi) : f x = true := by
  have h' := (allPow2_iff k lo _).mp h x h1 (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'; exact h'.resolve_left (by omega)

private lemma allLe_not_dvd {lo hi k x a : ℕ} {g : ℕ → ℕ}
    (h : allLe lo hi k (fun i ↦ a % g i != 0) = true) (hk : hi < lo + 2 ^ k)
    (h1 : lo ≤ x) (h2 : x ≤ hi) : ¬ g x ∣ a := by
  have h' := allLe_at h hk h1 h2; simp only [bne_iff_ne, ne_eq] at h'
  exact fun hd ↦ h' (Nat.mod_eq_zero_of_dvd hd)

private lemma not_hasTypeA_of_checks {k T N₀ D₀ : ℕ} (hp : (4 * k + 1).Prime)
    (hB : (k + T) / (3 * N₀ + 2) ≤ D₀ ∧ T - 1 < 2 ^ 5 ∧ N₀ < 1 + 2 ^ 7 ∧
      D₀ < 1 + 2 ^ 7 ∧ (k + 1 + T) / (4 * T + 2) < 1 + 2 ^ 8 ∧
      ((4 * k + 1 + 4 * ((k + 1 + T) / (4 * T + 2))) / (3 + 4 * T) + 1) / 4 < 1 + 2 ^ 8)
    (hc1 : allLe 0 (T - 1) 5 (fun t ↦ allLe 1 N₀ 7
      (fun n ↦ (k + 1 + t) % (n * (3 + 4 * t) - 1) != 0)) = true)
    (hc2 : allLe 0 (T - 1) 5 (fun t ↦ allLe 1 D₀ 7 (fun d ↦
      ((k + 1 + t) % d != 0) || (((k + 1 + t) / d + 1) % (3 + 4 * t) != 0))) = true)
    (hc3 : allLe 1 ((k + 1 + T) / (4 * T + 2)) 8 (fun d ↦
      allLe 1 (((4 * k + 1 + 4 * d) / (3 + 4 * T) + 1) / (4 * d)) 8
        (fun n ↦ (4 * k + 1 + 4 * d) % (4 * d * n - 1) != 0)) = true) :
    ¬ HasTypeA (4 * k + 1) := by
  obtain ⟨hD₀, hT, hN₀, hD₀k, hD₁k, hN₁k⟩ := hB; intro h
  obtain ⟨t, w, _, ⟨d, hd_eq⟩, ⟨n, hn_eq⟩⟩ := (hasTypeA_four_mul_add_one_iff_of_prime hp).mp h
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (by rw [← hn_eq]; omega : 0 < (3 + 4 * t) * n)
  have hw_eq : w = n * (3 + 4 * t) - 1 := by rw [Nat.mul_comm] at hn_eq; omega
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (by rw [← hd_eq]; omega : 0 < w * d)
  by_cases ht : t < T
  · by_cases hn : n ≤ N₀
    · exact allLe_not_dvd (allLe_at hc1 (by omega) (Nat.zero_le t) (by omega)) hN₀ hn_pos hn
        ⟨d, by rw [← hw_eq, hd_eq]⟩
    · have hw_ge : 3 * N₀ + 2 ≤ w := (by nlinarith)
      have hd_le : d ≤ D₀ := ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)).trans hD₀
      have hne := allLe_at (allLe_at hc2 (by omega) (Nat.zero_le t) (by omega)) hD₀k hd_pos hd_le
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hne
      have hdiv : (k + 1 + t) / d = w := by rw [hd_eq, Nat.mul_div_cancel w hd_pos]
      exact hne.elim (fun h1 ↦ h1 (Nat.mod_eq_zero_of_dvd ⟨w, by linarith⟩))
        (fun h2 ↦ h2 (by rw [hdiv]; exact Nat.mod_eq_zero_of_dvd ⟨n, hn_eq⟩))
  · have hd_le : d ≤ (k + 1 + T) / (4 * T + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
      have := Nat.mul_le_mul_left (4 * d - 1) (by omega : T ≤ t)
      have hw_ge : 2 + 4 * t ≤ w := (by nlinarith)
      zify [show 1 ≤ 4 * d by omega] at this ⊢; nlinarith
    have hmul_eq : (4 * d * n - 1) * (3 + 4 * t) = 4 * k + 1 + 4 * d := by
      have h4w : 4 * d * (w + 1) = 4 * d * n * (3 + 4 * t) := by rw [hn_eq]; ring
      zify [show 1 ≤ 4 * d * n by nlinarith] at h4w ⊢; nlinarith [hd_eq]
    have hdn_le : 4 * d * n - 1 ≤ (4 * k + 1 + 4 * d) / (3 + 4 * T) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left _ (by omega)).trans hmul_eq.le)
    have hn_le : n ≤ ((4 * k + 1 + 4 * d) / (3 + 4 * T) + 1) / (4 * d) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm]; omega)
    have hN₁ : ((4 * k + 1 + 4 * d) / (3 + 4 * T) + 1) / (4 * d) < 1 + 2 ^ 8 :=
      have h1 : 4 * k + 1 + 4 * d ≤ 4 * k + 1 + 4 * ((k + 1 + T) / (4 * T + 2)) := (by omega)
      ((Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right h1) 1)).trans
        (Nat.div_le_div_left (by omega : 4 ≤ 4 * d) (by decide : 0 < 4))).trans_lt hN₁k
    exact allLe_not_dvd (allLe_at hc3 hD₁k hd_pos hd_le) hN₁ hn_pos hn_le
      ⟨3 + 4 * t, hmul_eq.symm⟩

private lemma not_hasTypeB_of_checks {p U₀ D₀ U₁ : ℕ}
    (hU₁ : ∀ u, 4 * u ^ 2 ≤ p + 2 * u → u ≤ U₁)
    (hB : U₀ < 1 + 2 ^ 4 ∧ D₀ < 1 + 2 ^ 7 ∧ (p + U₀) / (4 * D₀ + 3) < 1 + 2 ^ 9 ∧
      U₁ < U₀ + 1 + 2 ^ 8 ∧ (p + 2 * U₁) / (4 * (U₀ + 1) ^ 2) < 1 + 2 ^ 7)
    (hc1 : allLe 1 U₀ 4 (fun u ↦ allLe 1 D₀ 7 (fun d ↦ (p + u) % (4 * d * u - 1) != 0)) = true)
    (hc2 : allLe 1 U₀ 4 (fun u ↦ allLe 1 ((p + U₀) / (4 * D₀ + 3)) 9
      (fun v ↦ ((p + u) % v != 0) || (((p + u) / v + 1) % (4 * u) != 0))) = true)
    (hc3 : allLe (U₀ + 1) U₁ 8 (fun u ↦ allLe 1 ((p + 2 * u) / (4 * u ^ 2)) 7
      (fun d ↦ (p + u) % (4 * d * u - 1) != 0)) = true) :
    ¬ HasTypeB p := by
  obtain ⟨hU₀b, hD₀b, hV₀b, hU₁b, hD₁b⟩ := hB; intro h
  obtain ⟨d, u₀, v₀, hbt⟩ := hasTypeB_iff.mp h
  obtain ⟨u, v, hbt', huv⟩ : ∃ u v : ℕ, IsTypeBTriple p d u v ∧ u ≤ v :=
    (le_total u₀ v₀).elim (fun h ↦ ⟨u₀, v₀, hbt, h⟩) (fun h ↦ ⟨v₀, u₀, hbt.swap_uv, h⟩)
  obtain ⟨_, hd, hu, hv, heq⟩ := isTypeBTriple_iff_eq.mp hbt'
  have h1 : 1 ≤ 4 * d * u := (by nlinarith)
  have hmul : (4 * d * u - 1) * v = p + u := by zify [h1]; linarith
  by_cases hu_small : u ≤ U₀
  · by_cases hd_small : d ≤ D₀
    · exact allLe_not_dvd (allLe_at hc1 hU₀b hu hu_small) hD₀b hd hd_small ⟨v, hmul.symm⟩
    · have hv_le : v ≤ (p + U₀) / (4 * D₀ + 3) := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
        have : 4 * D₀ + 4 ≤ 4 * d * u := (by nlinarith)
        nlinarith [hmul, show 4 * D₀ + 3 ≤ 4 * d * u - 1 by omega]
      have hne := allLe_at (allLe_at hc2 hU₀b hu hu_small) hV₀b hv hv_le
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hne
      exact hne.elim
        (fun h1' ↦ h1' (Nat.mod_eq_zero_of_dvd ⟨4 * d * u - 1, by rw [← hmul, mul_comm]⟩))
        (fun h2' ↦ h2' (by rw [← hmul, Nat.mul_div_cancel _ hv, Nat.sub_add_cancel h1]
                           exact Nat.mod_eq_zero_of_dvd ⟨d, by ring⟩))
  · have hu_gt : U₀ + 1 ≤ u := (by omega); have hu_le : u ≤ U₁ := hU₁ u (by nlinarith)
    have hd_le : d ≤ (p + 2 * u) / (4 * u ^ 2) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
    have hD_lt : (p + 2 * u) / (4 * u ^ 2) < 1 + 2 ^ 7 := by
      have hle := (Nat.div_le_div_right (c := 4 * u ^ 2) (by omega : p + 2 * u ≤ p + 2 * U₁)).trans
        (Nat.div_le_div_left (by nlinarith : 4 * (U₀ + 1) ^ 2 ≤ 4 * u ^ 2) (by positivity))
      omega
    exact allLe_not_dvd (allLe_at hc3 hU₁b hu_gt hu_le) hD_lt hd hd_le ⟨v, hmul.symm⟩

/-- Complementary example at `p = 66529`: prime, Type B triple `(128, 5, 26)`, no Type A. -/
theorem example_66529 :
    Nat.Prime 66529 ∧ IsTypeBTriple 66529 128 5 26 ∧ HasTypeB 66529 ∧ ¬ HasTypeA 66529 := by
  have hbt : IsTypeBTriple 66529 128 5 26 := by rw [isTypeBTriple_iff_eq]; decide
  refine ⟨by norm_num, hbt, hbt.hasTypeB, ?_⟩; change ¬ HasTypeA (4 * 16632 + 1)
  exact not_hasTypeA_of_checks (T := 20) (N₀ := 80) (D₀ := 70) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)

/-- Complementary example at `p = 23929`: prime, Type A triple `(176, 34, 119645)`, no Type B. -/
theorem example_23929 :
    Nat.Prime 23929 ∧ IsTypeATriple 23929 176 34 119645 ∧ HasTypeA 23929 ∧ ¬ HasTypeB 23929 := by
  have hat : IsTypeATriple 23929 176 34 119645 := by rw [isTypeATriple_iff_eq]; decide
  exact ⟨by norm_num, hat, hat.hasTypeA, not_hasTypeB_of_checks (U₀ := 10) (D₀ := 45) (U₁ := 78)
    (fun u hu ↦ by nlinarith) (by decide) (by decide) (by decide) (by decide)⟩

/-- Example `p = 83449`: prime, four distinct Type A triples, and no Type B solution. -/
theorem example_83449 :
    Nat.Prime 83449 ∧ IsTypeATriple 83449 321 65 500694 ∧ IsTypeATriple 83449 13 1605 12183554 ∧
      IsTypeATriple 83449 53 394 417245 ∧ IsTypeATriple 83449 17 1229 834490 ∧ ¬ HasTypeB 83449 :=
  ⟨by norm_num, by rw [isTypeATriple_iff_eq]; decide, by rw [isTypeATriple_iff_eq]; decide,
    by rw [isTypeATriple_iff_eq]; decide, by rw [isTypeATriple_iff_eq]; decide,
    not_hasTypeB_of_checks (U₀ := 12) (D₀ := 75) (U₁ := 145) (fun u hu ↦ by nlinarith)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- The four Type A triples of `83449` yield four pairwise distinct sorted Type II solutions,
refuting the paper's remark that `83449` has only two Type A/Type II solutions. -/
theorem example_83449_four_typeII :
    ∃ s₁ s₂ s₃ s₄ : ℕ × ℕ × ℕ, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₁ ≠ s₄ ∧ s₂ ≠ s₃ ∧ s₂ ≠ s₄ ∧ s₃ ≠ s₄ ∧
      Nat.IsErdosStrausTypeIISol 83449 s₁.1 s₁.2.1 s₁.2.2 ∧
      Nat.IsErdosStrausTypeIISol 83449 s₂.1 s₂.2.1 s₂.2.2 ∧
      Nat.IsErdosStrausTypeIISol 83449 s₃.1 s₃.2.1 s₃.2.2 ∧
      Nat.IsErdosStrausTypeIISol 83449 s₄.1 s₄.2.1 s₄.2.2 := by
  obtain ⟨hp, h1, h2, h3, h4, _⟩ := example_83449
  refine ⟨(321 * 65, 321 * 500694, 321 * 65 * 500694),
    (13 * 1605, 13 * 12183554, 13 * 1605 * 12183554),
    (53 * 394, 53 * 417245, 53 * 394 * 417245), (17 * 1229, 17 * 834490, 17 * 1229 * 834490),
    by decide, by decide, by decide, by decide, by decide, by decide,
    h1.isErdosStrausTypeIISol_of_le hp (by decide), h2.isErdosStrausTypeIISol_of_le hp (by decide),
    h3.isErdosStrausTypeIISol_of_le hp (by decide), h4.isErdosStrausTypeIISol_of_le hp (by decide)⟩

/-! ### 2. Elsholtz–Tao Parametrization -/

/-- The Elsholtz–Tao parametrization map `(a, b, c, d) ↦ (a b d, a c d n, b c d n)`. -/
def elsholtzTaoMap (n a b c d : ℕ) : ℕ × ℕ × ℕ := (a * b * d, a * c * d * n, b * c * d * n)

theorem elsholtzTaoMap_def (n a b c d : ℕ) :
    elsholtzTaoMap n a b c d = (a * b * d, a * c * d * n, b * c * d * n) := by rfl

@[simp, grind =]
theorem elsholtzTaoMap_apply (n a b c d : ℕ) :
    elsholtzTaoMap n a b c d = (a * b * d, a * c * d * n, b * c * d * n) := by rfl

/-- Any positive `(a, b, c, d)` solving `4 * a * b * c * d = a + b + c * n` yields an
Erdős–Straus solution `(a * b * d, a * c * d * n, b * c * d * n)`. -/
theorem isErdosStrausSol_elsholtzTao {n a b c d : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (heq : 4 * a * b * c * d = a + b + c * n) :
    Nat.IsErdosStrausSol n (a * b * d) (a * c * d * n) (b * c * d * n) :=
  Nat.isErdosStrausSol_iff.mpr ⟨hn, by positivity, by positivity, by positivity, by
    have h1 : 4 * (a * b * d) * (a * c * d * n) * (b * c * d * n) =
        (a * b * c * d ^ 2 * n ^ 2) * (4 * a * b * c * d) := by ring
    rw [h1, heq]; ring⟩

/-- When `(a * b * d).Coprime n`, the Elsholtz–Tao image is a Type II solution. -/
theorem isErdosStrausTypeIISol_elsholtzTao {n a b c d : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (heq : 4 * a * b * c * d = a + b + c * n)
    (hcop : (a * b * d).Coprime n) :
    Nat.IsErdosStrausTypeIISol n (a * b * d) (a * c * d * n) (b * c * d * n) :=
  Nat.isErdosStrausTypeIISol_iff.mpr
    ⟨isErdosStrausSol_elsholtzTao hn ha hb hc hd heq, hcop.symm,
      Nat.gcd_eq_left (dvd_mul_left n _), Nat.gcd_eq_left (dvd_mul_left n _)⟩

/-- For prime `p`, coprimality is automatic and every Elsholtz–Tao tuple yields a Type II
solution. -/
theorem isErdosStrausTypeIISol_elsholtzTao_of_prime {p a b c d : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (heq : 4 * a * b * c * d = a + b + c * p) :
    Nat.IsErdosStrausTypeIISol p (a * b * d) (a * c * d * p) (b * c * d * p) :=
  have hndvd : ¬ p ∣ a * b * d := fun h ↦
    (isErdosStrausSol_elsholtzTao hp.pos ha hb hc hd heq).not_all_dvd
      ⟨h, dvd_mul_left p _, dvd_mul_left p _⟩
  isErdosStrausTypeIISol_elsholtzTao hp.pos ha hb hc hd heq
    (hp.coprime_iff_not_dvd.mpr hndvd).symm

/-- Converse of the Elsholtz–Tao parametrization for every `n`: every `IsErdosStrausTypeIISol`
arises from positive `(a, b, c, d)` with `a.Coprime b` and `4 * a * b * c * d = a + b + c * n`. -/
theorem exists_elsholtzTao_of_isErdosStrausTypeIISol {n x y z : ℕ}
    (hII : Nat.IsErdosStrausTypeIISol n x y z) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧
      4 * a * b * c * d = a + b + c * n ∧ (x, y, z) = elsholtzTaoMap n a b c d := by
  obtain ⟨y₁, hy⟩ := hII.dvd_y; obtain ⟨z₁, hz⟩ := hII.dvd_z
  have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left (hy ▸ hII.sol.pos_y)
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ hII.sol.pos_z)
  have heq1 : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + n * y₁ * z₁ := Nat.eq_of_mul_eq_mul_left
    (pow_pos hII.sol.pos_n 2) (by have h := hII.sol.eq; rw [hy, hz] at h; ring_nf at h ⊢; linarith)
  set g := y₁.gcd z₁; have hg : 0 < g := Nat.gcd_pos_of_pos_left z₁ hy₁
  set a := y₁ / g; set b := z₁ / g
  have hga : g * a = y₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left y₁ z₁)
  have hgb : g * b = z₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right y₁ z₁)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hga.symm ▸ hy₁)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hgb.symm ▸ hz₁)
  have hcop : a.Coprime b := by
    have hdiv := Nat.gcd_div (Nat.gcd_dvd_left y₁ z₁) (Nat.gcd_dvd_right y₁ z₁)
    rwa [Nat.div_self hg] at hdiv
  have heq2 : 4 * x * g * a * b = x * (a + b) + n * g * a * b := Nat.eq_of_mul_eq_mul_left hg
    (by have h := heq1; rw [← hga, ← hgb] at h; ring_nf at h ⊢; linarith)
  have ha_dvd_x : a ∣ x := (Nat.coprime_self_add_right.mpr hcop).dvd_of_dvd_mul_right
    ((Nat.dvd_add_left (⟨n * g * b, by ring⟩ : a ∣ n * g * a * b)).mp
      ⟨4 * x * g * b, by rw [← heq2]; ring⟩)
  have hb_dvd_x : b ∣ x := (Nat.coprime_add_self_right.mpr hcop.symm).dvd_of_dvd_mul_right
    ((Nat.dvd_add_left (⟨n * g * a, by ring⟩ : b ∣ n * g * a * b)).mp
      ⟨4 * x * g * a, by rw [← heq2]; ring⟩)
  obtain ⟨d, hd_eq⟩ := hcop.mul_dvd_of_dvd_of_dvd ha_dvd_x hb_dvd_x
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hd_eq ▸ hII.sol.pos_x)
  have heq3 : 4 * d * g * a * b = d * (a + b) + n * g := Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos ha hb) (by have h := heq2; rw [hd_eq] at h; ring_nf at h ⊢; linarith)
  have hd_dvd_ng : d ∣ n * g := (Nat.dvd_add_right ⟨a + b, by ring⟩).mp
    (⟨4 * g * a * b, by rw [← heq3]; ring⟩ : d ∣ d * (a + b) + n * g)
  obtain ⟨c, hc_eq⟩ := ((Nat.coprime_iff_gcd_eq_one.mpr hII.gcd_x).coprime_dvd_right
    ⟨a * b, by rw [hd_eq]; ring⟩).symm.dvd_of_dvd_mul_left hd_dvd_ng
  have hc : 0 < c := Nat.pos_of_mul_pos_left (hc_eq ▸ hg)
  have heq4 : 4 * a * b * c * d = a + b + c * n := Nat.eq_of_mul_eq_mul_left hd
    (by have h := heq3; rw [hc_eq] at h; ring_nf at h ⊢; linarith)
  refine ⟨a, b, c, d, ha, hb, hc, hd, hcop, heq4, ?_⟩
  rw [elsholtzTaoMap_apply, hd_eq, hy, hz, ← hga, ← hgb, hc_eq]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Setting `a = 1` in the Elsholtz–Tao parametrization yields a Type A triple `(d, b, c * n)`. -/
theorem isTypeATriple_of_elsholtzTao_left {n b c d : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (heq : 4 * 1 * b * c * d = 1 + b + c * n) : IsTypeATriple n d b (c * n) :=
  isTypeATriple_iff_eq.mpr ⟨hn, hd, hb, Nat.mul_pos hc hn, by nlinarith⟩

/-- Setting `b = 1` in the Elsholtz–Tao parametrization yields a Type A triple `(d, a, c * n)`. -/
theorem isTypeATriple_of_elsholtzTao_right {n a c d : ℕ} (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (heq : 4 * a * 1 * c * d = a + 1 + c * n) : IsTypeATriple n d a (c * n) :=
  isTypeATriple_iff_eq.mpr ⟨hn, hd, ha, Nat.mul_pos hc hn, by nlinarith⟩

/-- Setting `c = 1` in the Elsholtz–Tao parametrization yields a Type B triple `(d, a, b)`. -/
theorem isTypeBTriple_of_elsholtzTao {n a b d : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (heq : 4 * a * b * 1 * d = a + b + 1 * n) : IsTypeBTriple n d a b :=
  isTypeBTriple_iff_eq.mpr ⟨hn, hd, ha, hb, by linarith⟩

/-- Setting `d = 1` in the Elsholtz–Tao parametrization yields a Type C triple `(a, b, c)`. -/
theorem isTypeCTriple_of_elsholtzTao {n a b c : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (heq : 4 * a * b * c * 1 = a + b + c * n) : IsTypeCTriple n a b c :=
  isTypeCTriple_iff_eq.mpr ⟨hn, ha, hb, hc, by linarith⟩

/-! ### 3. Theorem 8: Polynomial Characterizations (`polyP`, `polyQ`, `polyR`) -/

/-- Part (i), forward direction for any `a > 0`: `(a : ℤ) = polyP x y t` implies `HasTypeB a`. -/
theorem hasTypeB_of_eq_polyP {a : ℕ} {x y t : ℤ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (heq : (a : ℤ) = polyP x y t) : HasTypeB a := by
  obtain ⟨hx_pos, hy_pos⟩ := pos_of_polyP_pos (by rw [← heq]; positivity) hx hy ht
  set x' := x.natAbs; set y' := y.natAbs; set t' := t.natAbs
  have hx' : 0 < x' := (by omega); have hy' : 0 < y' := (by omega)
  have hcast : (a : ℤ) = (4 * (x' : ℤ) * y' - 1) * (3 + 4 * t') - 4 * (x' : ℤ) ^ 2 * y' := by
    rw [heq, polyP_def, Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy, Int.natAbs_of_nonneg ht]
  have h4yx : 1 ≤ 4 * y' * x' := by nlinarith
  have hmul_z : ((4 * y' * x' - 1 : ℕ) : ℤ) * (3 + 4 * (t' : ℤ) - x') = ((a + x' : ℕ) : ℤ) := by
    zify [h4yx]; linarith
  have h4 : (0 : ℤ) < ((4 * y' * x' - 1 : ℕ) : ℤ) := (by zify [h4yx]; nlinarith)
  have hm_pos_z : 0 < 3 + 4 * (t' : ℤ) - x' := (by nlinarith [hmul_z])
  have hm_eq : (4 * y' * x' - 1) * (3 + 4 * t' - x') = a + x' := by
    zify [h4yx, show x' ≤ 3 + 4 * t' by omega]; linarith
  exact (hasTypeB_iff_exists_dvd ha).mpr ⟨y', x', hy', hx', ⟨_, hm_eq.symm⟩⟩

/-- General characterization of `HasTypeB a` by `polyP` for any `a` with `a % 4 = 1`. -/
theorem hasTypeB_iff_exists_eq_polyP_of_mod_four_eq_one {a : ℕ} (ha4 : a % 4 = 1) :
    HasTypeB a ↔ ∃ x y t : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ (a : ℤ) = polyP x y t := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, _, _, hx, hy, ht, heq⟩ ↦
    hasTypeB_of_eq_polyP (by omega) hx hy ht heq⟩
  set k := a / 4; have hk : 4 * k + 1 = a := by omega
  obtain ⟨t, x, b, _, _, ⟨y, hy_eq⟩, hsum⟩ := (hasTypeB_four_mul_add_one_iff k).mp (hk.symm ▸ hB)
  refine ⟨x, y, t, by omega, by omega, by omega, ?_⟩
  have hb_z : (x : ℤ) + b = 3 + 4 * t := (by exact_mod_cast hsum)
  have hy_z : (k : ℤ) + 1 + t = x * b * y := (by exact_mod_cast hy_eq)
  rw [polyP_def, ← hk]; push_cast; nlinarith

/-- Theorem 8 (i): a prime `p ≡ 1 [MOD 4]` has Type B iff it lies in the nonnegative image of
`polyP`. -/
theorem t8_polyP_iff {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    HasTypeB p ↔ ∃ x y t : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ (p : ℤ) = polyP x y t :=
  ⟨(hasTypeB_iff_exists_eq_polyP_of_mod_four_eq_one hp4).mp,
    fun ⟨_, _, _, hx, hy, ht, heq⟩ ↦ hasTypeB_of_eq_polyP hp.pos hx hy ht heq⟩

/-- Part (ii), forward direction for any `a > 0`: `(a : ℤ) = polyQ x y t` implies `HasTypeA a`. -/
theorem hasTypeA_of_eq_polyQ {a : ℕ} {x y t : ℤ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (heq : (a : ℤ) = polyQ x y t) : HasTypeA a := by
  obtain ⟨hx_pos, hy_pos⟩ := pos_of_polyQ_pos (by rw [← heq]; positivity) hx hy ht
  set x' := x.natAbs; set y' := y.natAbs; set t' := t.natAbs
  have hcast : (a : ℤ) = (4 * (x' : ℤ) * y' - 1) * (3 + 4 * t') - 4 * y' := by
    rw [heq, polyQ_def, Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy, Int.natAbs_of_nonneg ht]
  have hdvd_nat : 4 * y' * x' - 1 ∣ a + 4 * y' :=
    ⟨3 + 4 * t', by zify [show 1 ≤ 4 * y' * x' by nlinarith]; linarith⟩
  exact hasTypeA_of_dvd_add_four_mul ha (by omega) (by omega) hdvd_nat

/-- Theorem 8 (ii): a prime `p ≡ 1 [MOD 4]` has Type A iff it lies in the nonnegative image of
`polyQ`. -/
theorem t8_polyQ_iff {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    HasTypeA p ↔ ∃ x y t : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ (p : ℤ) = polyQ x y t := by
  refine ⟨fun hA ↦ ?_, fun ⟨_, _, _, hx, hy, ht, heq⟩ ↦ hasTypeA_of_eq_polyQ hp.pos hx hy ht heq⟩
  set k := p / 4; have hk : 4 * k + 1 = p := by omega
  obtain ⟨t, w, _, ⟨y, hy_eq⟩, ⟨x, hx_eq⟩⟩ :=
    (hasTypeA_four_mul_add_one_iff_of_prime (hk.symm ▸ hp)).mp (hk.symm ▸ hA)
  refine ⟨x, y, t, by omega, by omega, by omega, ?_⟩
  have h1 : (w : ℤ) + 1 = (3 + 4 * t) * x := (by exact_mod_cast hx_eq)
  have h2 : (k : ℤ) + 1 + t = w * y := (by exact_mod_cast hy_eq)
  rw [polyQ_def, ← hk]; push_cast; nlinarith

/-- Part (iii), general forward direction for any `n > 0`: `(n : ℤ) = polyR x y t z` produces
`u := z' * (3 + 4 * t') - x' > 0` and `IsErdosStrausSol n (x' * y' * u) (n * z' * x' * y')
(n * z' * y' * u)`. -/
theorem isErdosStrausSol_of_eq_polyR {n : ℕ} {x y t z : ℤ} (hn : 0 < n) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hz : 0 ≤ z) (heq : (n : ℤ) = polyR x y t z) :
    let x' := x.natAbs; let y' := y.natAbs; let t' := t.natAbs; let z' := z.natAbs
    let u := z' * (3 + 4 * t') - x'
    0 < x' ∧ 0 < y' ∧ 0 < z' ∧ 0 < u ∧
      Nat.IsErdosStrausSol n (x' * y' * u) (n * z' * x' * y') (n * z' * y' * u) := by
  obtain ⟨hx_pos, hy_pos, hz_pos⟩ := pos_of_polyR_pos (by rw [← heq]; positivity) hx hy ht hz
  set x' := x.natAbs; set y' := y.natAbs; set t' := t.natAbs; set z' := z.natAbs
  have hx' : 0 < x' := (by omega); have hy' : 0 < y' := (by omega); have hz' : 0 < z' := (by omega)
  have hcast : (n : ℤ) = (4 * (x' : ℤ) * y' * z' - 1) * (3 + 4 * t') - 4 * (x' : ℤ) ^ 2 * y' :=
    by rw [heq, polyR_def, Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy,
      Int.natAbs_of_nonneg ht, Int.natAbs_of_nonneg hz]
  have hlt : x' < z' * (3 + 4 * t') := by
    have hid : 4 * (x' : ℤ) * y' * (z' * (3 + 4 * t') - x') = n + (3 + 4 * t') := (by linarith)
    have : 0 < (z' : ℤ) * (3 + 4 * t') - x' :=
      by nlinarith [hid, (by positivity : (0 : ℤ) < 4 * x' * y')]
    exact_mod_cast (by linarith : (x' : ℤ) < (z' : ℤ) * (3 + 4 * t'))
  set u := z' * (3 + 4 * t') - x'; have hu : 0 < u := Nat.sub_pos_of_lt hlt
  have h4xyu : 4 * x' * y' * u = n + (3 + 4 * t') := by dsimp only [u]; zify [hlt.le]; linarith
  have hET : 4 * x' * u * z' * y' = x' + u + z' * n := by
    have hxu : z' * (3 + 4 * t') = x' + u := (by omega); nlinarith [h4xyu, hxu]
  refine ⟨hx', hy', hz', hu, ?_⟩
  convert isErdosStrausSol_elsholtzTao hn hx' hu hz' hy' hET using 1 <;> ring

/-- When `p` is prime and `(p : ℤ) = polyR x y t z` with `x, y, t, z ≥ 0`, `p` admits a Type II
Erdős–Straus solution. -/
theorem hasErdosStrausTypeII_of_eq_polyR_of_prime {p : ℕ} {x y t z : ℤ} (hp : p.Prime)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hz : 0 ≤ z) (heq : (p : ℤ) = polyR x y t z) :
    Nat.HasErdosStrausTypeII p := by
  obtain ⟨_, _, _, _, hsol⟩ := isErdosStrausSol_of_eq_polyR hp.pos hx hy ht hz heq
  set x' := x.natAbs; set y' := y.natAbs; set z' := z.natAbs
  set u := z' * (3 + 4 * t.natAbs) - x'
  have hndvd : ¬ p ∣ x' * y' * u := fun h ↦
    hsol.not_all_dvd ⟨h, ⟨z' * x' * y', by ring⟩, ⟨z' * y' * u, by ring⟩⟩
  have hII := Nat.isErdosStrausTypeIISol_iff.mpr ⟨hsol, hp.coprime_iff_not_dvd.mpr hndvd,
    Nat.gcd_eq_left ⟨z' * x' * y', by ring⟩, Nat.gcd_eq_left ⟨z' * y' * u, by ring⟩⟩
  exact (le_total (p * z' * x' * y') (p * z' * y' * u)).elim
    (fun h ↦ Nat.hasErdosStrausTypeII_iff.mpr ⟨_, _, _, hII.lt_y.le, h, hII⟩)
    (fun h ↦ Nat.hasErdosStrausTypeII_iff.mpr ⟨_, _, _, hII.lt_z.le, h, hII.swap_yz⟩)

/-- Composite sharpness at `n = 21`: `(21 : ℤ) = polyR 1 3 0 1`, yet `21` has no Type II
solution, showing primality (or coprimality) is necessary in Theorem 8 (iii). -/
theorem polyR_twenty_one_not_hasErdosStrausTypeII :
    (21 : ℤ) = polyR 1 3 0 1 ∧ ¬ Nat.HasErdosStrausTypeII 21 := by
  refine ⟨by rw [polyR_def]; norm_num, fun h ↦ ?_⟩
  obtain ⟨x, y, z, _, _, hII⟩ := Nat.hasErdosStrausTypeII_iff.mp h
  obtain ⟨y₁, hy⟩ := hII.dvd_y; obtain ⟨z₁, hz⟩ := hII.dvd_z
  have hx := hII.sol.pos_x; have hy₁ := Nat.pos_of_mul_pos_left (hy ▸ hII.sol.pos_y)
  have hz₁ := Nat.pos_of_mul_pos_left (hz ▸ hII.sol.pos_z)
  have h21 := hII.sol.eq; rw [hy, hz] at h21
  have heq : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + 21 * y₁ * z₁ :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 21 ^ 2) (by ring_nf at h21 ⊢; linarith)
  have hyz₁ : y₁ + z₁ ≤ 2 * (y₁ * z₁) := by nlinarith
  have hx_lt : 21 < 4 * x :=
    Nat.lt_of_mul_lt_mul_right (by nlinarith [Nat.mul_pos hx (by omega : 0 < y₁ + z₁)])
  have hx_le : 4 * x ≤ 2 * x + 21 :=
    Nat.le_of_mul_le_mul_right (by nlinarith) (Nat.mul_pos hy₁ hz₁)
  have hgcd := hII.gcd_x
  rcases (by omega : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10) with
    rfl | rfl | rfl | rfl | rfl <;> norm_num at hgcd
  all_goals rcases (by omega : y₁ = 1 ∨ z₁ = 1 ∨ (2 ≤ y₁ ∧ 2 ≤ z₁)) with rfl | rfl | ⟨_, _⟩ <;>
    first | (simp only [mul_one] at heq; omega) | nlinarith

/-- Part (iii), general converse for any `n` with `n % 4 = 1`: every `IsErdosStrausTypeIISol`
for `n` (even composite) places `n` in the nonnegative image of `polyR`. -/
theorem exists_eq_polyR_of_isErdosStrausTypeIISol {n x y z : ℕ} (hn4 : n % 4 = 1)
    (hII : Nat.IsErdosStrausTypeIISol n x y z) :
    ∃ a d t c : ℤ, 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ t ∧ 0 ≤ c ∧ (n : ℤ) = polyR a d t c := by
  obtain ⟨a, b, c, d, _, _, hc, _, _, hET, _⟩ := exists_elsholtzTao_of_isErdosStrausTypeIISol hII
  obtain ⟨w, hw⟩ : c ∣ a + b := ⟨4 * a * b * d - n, by
    zify [Nat.le_of_mul_le_mul_left (by nlinarith : c * n ≤ c * (4 * a * b * d)) hc]; linarith⟩
  have hnw : n + w = 4 * (a * b * d) := Nat.eq_of_mul_eq_mul_left hc (by nlinarith)
  set t := w / 4; have ht_eq : w = 3 + 4 * t := by omega
  refine ⟨a, d, t, c, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (a : ℤ) + b = c * (3 + 4 * t) := (by exact_mod_cast hw.trans (by rw [ht_eq]))
  have h2 : (n : ℤ) + (3 + 4 * t) = 4 * (a * b * d) := (by exact_mod_cast ht_eq ▸ hnw)
  rw [polyR_def]; nlinarith

/-- Any `n ≡ 1 [MOD 4]` with `Nat.HasErdosStrausTypeII n` lies in the nonnegative image of
`polyR`. -/
theorem exists_eq_polyR_of_hasErdosStrausTypeII {n : ℕ} (hn4 : n % 4 = 1)
    (h : Nat.HasErdosStrausTypeII n) :
    ∃ x y t z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ 0 ≤ z ∧ (n : ℤ) = polyR x y t z :=
  let ⟨_, _, _, _, _, hII⟩ := Nat.hasErdosStrausTypeII_iff.mp h
  exists_eq_polyR_of_isErdosStrausTypeIISol hn4 hII

/-- Theorem 8 (iii): a prime `p ≡ 1 [MOD 4]` admits a Type II Erdős–Straus solution iff `p` lies
in the nonnegative image of `polyR`. -/
theorem t8_polyR_iff {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    Nat.HasErdosStrausTypeII p ↔
      ∃ x y t z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ 0 ≤ z ∧ (p : ℤ) = polyR x y t z :=
  ⟨exists_eq_polyR_of_hasErdosStrausTypeII hp4, fun ⟨_, _, _, _, hx, hy, ht, hz, heq⟩ ↦
    hasErdosStrausTypeII_of_eq_polyR_of_prime hp hx hy ht hz heq⟩

/-! ### 4. Remarks 1 & 2 (Specializations and Shared Type A/B Solutions) & Non-Vacuity -/

/-- Remark 1 (`polyR_one_right`): `(a : ℤ) = polyR x y t 1` reduces to `(a : ℤ) = polyP x y t`
and yields `HasTypeB a` for every `a > 0`. -/
theorem hasTypeB_of_eq_polyR_one_right {a : ℕ} {x y t : ℤ} (ha : 0 < a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (heq : (a : ℤ) = polyR x y t 1) :
    (a : ℤ) = polyP x y t ∧ HasTypeB a := by
  rw [polyR_one_right] at heq; exact ⟨heq, hasTypeB_of_eq_polyP ha hx hy ht heq⟩

/-- Remark 1 (`polyR_one_left`): `(a : ℤ) = polyR 1 y t x` reduces to `(a : ℤ) = polyQ x y t`
and yields `HasTypeA a` for every `a > 0`. -/
theorem hasTypeA_of_eq_polyR_one_left {a : ℕ} {x y t : ℤ} (ha : 0 < a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (heq : (a : ℤ) = polyR 1 y t x) :
    (a : ℤ) = polyQ x y t ∧ HasTypeA a := by
  rw [polyR_one_left] at heq; exact ⟨heq, hasTypeA_of_eq_polyQ ha hx hy ht heq⟩

/-- Remark 2: for `1 ≤ y`, `0 ≤ t`, and `(a : ℤ) = polyP 1 y t`, we have
`polyP 1 y t = polyQ 1 y t`, `0 < a`, `4 * y.natAbs - 1 ∣ a + 1`, and a shared Type A / Type B
triple `(y' * (2 + 4 * t'), y' * a, y' * (2 + 4 * t') * a)`. -/
theorem shared_typeA_typeB_of_eq_polyP_one {a : ℕ} {y t : ℤ} (hy : 1 ≤ y) (ht : 0 ≤ t)
    (heq : (a : ℤ) = polyP 1 y t) :
    let y' := y.natAbs; let u := 2 + 4 * t.natAbs
    0 < a ∧ (a : ℤ) = polyQ 1 y t ∧ 4 * y' - 1 ∣ a + 1 ∧
      IsTypeATriple a y' u a ∧ IsTypeBTriple a y' 1 u ∧
      y' * u = y' * 1 * u ∧ y' * a = y' * 1 * a ∧ y' * u * a = y' * u * a := by
  set y' := y.natAbs; set t' := t.natAbs; set u := 2 + 4 * t'
  have ha_pos : 0 < a := by
    have : (5 : ℤ) ≤ a := by rw [heq, polyP_def]; simp only [one_pow, mul_one]; nlinarith
    omega
  have heq' : (a : ℤ) = (4 * (y' : ℤ) - 1) * (3 + 4 * t') - 4 * y' := by
    rw [heq, polyP_def, Int.natAbs_of_nonneg (by omega : 0 ≤ y), Int.natAbs_of_nonneg ht]; ring
  have hdvd : (4 * y' - 1) * u = a + 1 := by
    zify [show 1 ≤ 4 * y' by omega]; push_cast [u]; linarith
  have h4yu : 4 * y' * u = a + 1 + u := by zify [show 1 ≤ 4 * y' by omega] at hdvd ⊢; linarith
  exact ⟨ha_pos, heq.trans ((polyP_eq_polyQ_iff_of_nonneg zero_le_one hy).mpr rfl),
    ⟨u, hdvd.symm⟩, isTypeATriple_iff_eq.mpr ⟨ha_pos, by omega, by omega, ha_pos, by nlinarith⟩,
    isTypeBTriple_iff_eq.mpr ⟨ha_pos, by omega, Nat.one_pos, by omega, by linarith⟩,
    by ring, by ring, by ring⟩

/-- Equivalence of shared Type A / Type B solutions for a prime `p ≡ 1 [MOD 4]` with the `x = 1`
locus `polyP 1 y t = polyQ 1 y t` (`1 ≤ y`, `0 ≤ t`). -/
theorem shared_typeA_typeB_iff_eq_polyP_one_of_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ d u v D U V : ℕ, IsTypeATriple p d u v ∧ IsTypeBTriple p D U V ∧
      d * u = D * U * V ∧ d * v = D * U * p ∧ d * u * v = D * V * p) ↔
      ∃ y t : ℤ, 1 ≤ y ∧ 0 ≤ t ∧ (p : ℤ) = polyP 1 y t ∧ polyP 1 y t = polyQ 1 y t := by
  rw [hasTypeA_and_hasTypeB_shared_iff_of_prime hp]; constructor
  · rintro ⟨d, hd, ⟨u, hu_eq⟩⟩
    have hu_mod : u % 4 = 2 := by
      have hmul : 4 * (d * u) - u = p + 1 := by rw [hu_eq, Nat.sub_mul, one_mul]; ring
      zify [show u ≤ 4 * (d * u) by nlinarith] at hmul; omega
    set t := (u - 2) / 4; have hu_val : u = 2 + 4 * t := by omega
    refine ⟨(d : ℤ), (t : ℤ), by omega, Int.natCast_nonneg t, ?_,
      (polyP_eq_polyQ_iff_of_nonneg zero_le_one (by omega)).mpr rfl⟩
    have hmul' : ((4 * d - 1 : ℕ) : ℤ) * (2 + 4 * t) = p + 1 := by
      exact_mod_cast (by rw [← hu_val]; exact hu_eq.symm : (4 * d - 1) * (2 + 4 * t) = p + 1)
    rw [polyP_def]; zify [show 1 ≤ 4 * d by omega] at hmul'; linarith
  · rintro ⟨y, t, hy, ht, heq, _⟩
    exact ⟨y.natAbs, by omega, (shared_typeA_typeB_of_eq_polyP_one hy ht heq).2.2.1⟩

/-- Joint non-vacuity check at `p = 5`: `polyP 1 1 0 = polyQ 1 1 0 = polyR 1 1 0 1 = 5`, matching
the shared Type A / Type B / Type II solution `(2, 5, 10)`. -/
theorem polyP_five_polyQ_five_polyR_five :
    (5 : ℤ) = polyP 1 1 0 ∧ (5 : ℤ) = polyQ 1 1 0 ∧ (5 : ℤ) = polyR 1 1 0 1 ∧
      IsTypeATriple 5 1 2 5 ∧ IsTypeBTriple 5 1 1 2 ∧ Nat.IsErdosStrausTypeIISol 5 2 5 10 :=
  ⟨by rw [polyP_def]; norm_num, by rw [polyQ_def]; norm_num, by rw [polyR_def]; norm_num,
    isTypeATriple_five, isTypeBTriple_five,
    isTypeBTriple_five.isErdosStrausTypeIISol (by norm_num : Nat.Prime 5)⟩

end Papers.arxiv_2404_01508
