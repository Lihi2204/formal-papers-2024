module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.CosetCSPLifting
public import Papers.arxiv_2407_09097.TseitinLifting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group Coset-CSP Limitations and Classification (Theorems 6.3 and 1.2)

This module proves:
- **Theorem 6.3 (`thm_counterexampleSymmetricGroup`)**: for every `d ≥ 18` and every sublinear
  function `k ∈ o(n)`, none of `ℤ`-affine `k`-consistency, `BLP+AIP`, `BA^k`, or `CLAP` solves
  `CSP(Sym_d^[2])`.
- **Theorem 1.2 (`thm_mainPowerOnGroupCSPs`)**: full three-part classification for Abelian groups,
  `Sym_18^[2]`, and odd-order `2`-nilpotent groups (with the explicit non-Abelian witness
  `SemidirectZ9Z3 ≅ ℤ₉ ⋊ ℤ₃`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-- Monotonicity/scaling helper for sublinear functions: if `k ∈ o(n)`, then for any constants
`a, b, c ≥ 0`, `n ↦ max c (a * sup_{m ≤ b * n} k m)` is also sublinear. -/
theorem isSublinear_sup_scale {k : ℕ → ℕ} (hk : IsSublinear k) (a b c : ℕ) :
    IsSublinear (fun n ↦ max c (a * (Finset.range (b * n + 1)).sup k)) := by
  rw [isSublinear_iff] at hk ⊢
  intro ε hε
  have hden : (0 : ℝ) < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
  have hε' : 0 < ε / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := div_pos hε hden
  obtain ⟨M, hM⟩ := hk _ hε'
  let C₀ : ℕ := max c (a * (Finset.range (M + 1)).sup k)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C₀ : ℝ) / ε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hsup : (Finset.range (b * n + 1)).sup k ≤
      max ((Finset.range (M + 1)).sup k) ((Finset.range (b * n + 1)).sup fun m ↦
        if M ≤ m then k m else 0) := by
    refine Finset.sup_le fun m hm ↦ ?_
    by_cases hMm : M ≤ m
    · refine le_trans ?_ (le_max_right _ _)
      have := Finset.le_sup (f := fun t ↦ if M ≤ t then k t else 0) hm
      simpa [hMm] using this
    · refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := k) (Finset.mem_range.mpr (by omega))
  have htail :
      ((a * (Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0 : ℕ) : ℝ) ≤
      ε * (n : ℝ) := by
    have hle_nat : ∀ m ∈ Finset.range (b * n + 1),
        (((if M ≤ m then k m else 0) : ℕ) : ℝ) ≤
          (ε / (((a : ℝ) + 1) * ((b : ℝ) + 1))) * ((b : ℝ) * (n : ℝ)) := fun m hm ↦ by
      split_ifs with hMm
      · have h1 := hM m hMm
        have hmbn : (m : ℝ) ≤ (b : ℝ) * (n : ℝ) := by
          have : m ≤ b * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact_mod_cast this
        exact h1.trans (mul_le_mul_of_nonneg_left hmbn hε'.le)
      · simpa only [Nat.cast_zero] using
          mul_nonneg hε'.le (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n))
    have hsup_r : (((Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0 : ℕ) : ℝ) ≤
        (ε / (((a : ℝ) + 1) * ((b : ℝ) + 1))) * ((b : ℝ) * (n : ℝ)) := by
      rcases Finset.eq_empty_or_nonempty (Finset.range (b * n + 1)) with hemp | hne
      · simp only [hemp, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
        exact mul_nonneg hε'.le (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n))
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun m ↦ if M ≤ m then k m else 0)
        rw [hmax]; exact hle_nat m hm
    rw [Nat.cast_mul]
    have h1 : (a : ℝ) * (((Finset.range (b * n + 1)).sup fun m ↦
          if M ≤ m then k m else 0 : ℕ) : ℝ) ≤
        (a : ℝ) * ((ε / (((a : ℝ) + 1) * ((b : ℝ) + 1))) * ((b : ℝ) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hsup_r (Nat.cast_nonneg a)
    have h2 : (a : ℝ) * (b : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    have h3 : (a : ℝ) * ((ε / (((a : ℝ) + 1) * ((b : ℝ) + 1))) * ((b : ℝ) * (n : ℝ))) =
        ((a : ℝ) * (b : ℝ) / (((a : ℝ) + 1) * ((b : ℝ) + 1))) * (ε * (n : ℝ)) := by ring
    have h4 : (a : ℝ) * (b : ℝ) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤ 1 :=
      (div_le_one hden).mpr h2
    have h5 : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
    nlinarith
  have hC0 : (C₀ : ℝ) ≤ ε * (n : ℝ) := by
    have hn' : (C₀ : ℝ) / ε < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hn)
    have hlt := (div_lt_iff₀ hε).mp hn'
    linarith
  have hbound : max c (a * (Finset.range (b * n + 1)).sup k) ≤
      max C₀ (a * (Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0) := by
    refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
    have hmul_max : ∀ x y : ℕ, a * max x y = max (a * x) (a * y) := fun x y ↦ by
      rcases le_total x y with h | h <;> simp [h, Nat.mul_le_mul_left]
    calc a * (Finset.range (b * n + 1)).sup k
        ≤ a * max ((Finset.range (M + 1)).sup k)
            ((Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0) :=
          Nat.mul_le_mul_left a hsup
      _ = max (a * (Finset.range (M + 1)).sup k)
            (a * (Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0) :=
          hmul_max _ _
      _ ≤ max C₀ (a * (Finset.range (b * n + 1)).sup fun m ↦ if M ≤ m then k m else 0) :=
          max_le_max (le_max_right _ _) le_rfl
  exact (Nat.cast_le.mpr hbound).trans (by rw [Nat.cast_max]; exact max_le hC0 htail)

/-- Upper bound on the number of active constraints of `tseitinStruct H lam`: at most `|V|`. -/
private theorem card_cosetConstraint_tseitin_le {V Γ : Type} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    Nat.card (CosetConstraint Γ 3 G.edgeSet) ≤ Fintype.card V := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  have hex : ∀ C : CosetConstraint Γ 3 G.edgeSet,
      ∃ v : V, ∃ hk : (incEdgeFinset G v).card = C.1,
        C.2.2.1 = (fun i ↦ incEdgeTuple G v (finCongr hk.symm i)) ∧
        C.2.1.1 = {a | ∏ i : Fin C.1, a i ^ incSign H v (C.2.2.1 i) = lam v} := by
    intro ⟨k, R, t, hrel⟩
    exact hrel
  let toV : CosetConstraint Γ 3 G.edgeSet → V := fun C ↦ (hex C).choose
  have hinj : Function.Injective toV := by
    intro C₁ C₂ h
    have h₁ := (hex C₁).choose_spec
    have h₂ := (hex C₂).choose_spec
    rcases C₁ with ⟨k₁, R₁, t₁, hr₁⟩
    rcases C₂ with ⟨k₂, R₂, t₂, hr₂⟩
    dsimp only [toV] at h
    obtain ⟨hk₁, ht₁, hR₁⟩ := h₁
    obtain ⟨hk₂, ht₂, hR₂⟩ := h₂
    dsimp only at hk₁ hk₂ ht₁ ht₂ hR₁ hR₂
    have hv : (hex ⟨k₁, R₁, t₁, hr₁⟩).choose = (hex ⟨k₂, R₂, t₂, hr₂⟩).choose := h
    have hk : k₁ = k₂ := by rw [← hk₁, hv, hk₂]
    subst hk
    have ht : t₁ = t₂ := by
      have hstep : ∀ (v₁ v₂ : V) (heq : v₁ = v₂) (hk₁' : (incEdgeFinset G v₁).card = k₁)
          (hk₂' : (incEdgeFinset G v₂).card = k₁),
          (fun i ↦ incEdgeTuple G v₁ (finCongr hk₁'.symm i)) =
          (fun i ↦ incEdgeTuple G v₂ (finCongr hk₂'.symm i)) := by
        rintro v₁ _ rfl _ _; rfl
      rw [ht₁, ht₂]
      exact hstep _ _ hv hk₁ hk₂
    subst ht
    have hR : R₁ = R₂ := by
      apply Subtype.ext
      rw [hR₁, hR₂, hv]
    subst hR
    rfl
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective toV hinj

/-- Subgroup cardinality bound for every constraint of a `3`-regular Tseitin system over `Γ`:
each constraint subgroup has cardinality `|Γ|^2`. -/
private theorem card_cfiCosetSubgroup_tseitin {V Γ : Type} [Fintype V] [CommGroup Γ] [Fintype Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (hreg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj; G.IsRegularOfDegree 3) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    ∀ C : CosetConstraint Γ 3 G.edgeSet,
      Nat.card (cfiCosetSubgroup C.2.1) = Fintype.card Γ ^ 2 := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  rintro ⟨k, R, t, hrel⟩
  obtain ⟨v, hk, ht, hR⟩ := hrel
  have hk3 : k = 3 := by
    rw [← hk, card_incEdgeFinset, hreg v]
  subst hk3
  have ht_mem : ∀ j : Fin 3, v ∈ (t j).1 := fun j ↦ by
    rw [ht]
    exact mem_incEdgeFinset.mp (incEdgeTuple_mem G v _)
  let φ : (Fin 3 → Γ) →* Γ :=
    { toFun := fun a ↦ ∏ j : Fin 3, a j ^ incSign H v (t j)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_zpow, Finset.prod_mul_distrib] }
  have hker : cfiCosetSubgroup R = φ.ker := by
    have hcos := cfiCoset_eq R
    have hδ_mem : cfiCosetRep R ∈ R.1 := by
      rw [hcos]; exact ⟨1, (cfiCosetSubgroup R).one_mem, one_mul _⟩
    have hφδ : φ (cfiCosetRep R) = lam v := by rw [hR] at hδ_mem; exact hδ_mem
    ext d
    constructor
    · intro hd
      have hmem : d * cfiCosetRep R ∈ R.1 := by rw [hcos]; exact ⟨d, hd, rfl⟩
      rw [hR] at hmem
      have hmul : φ d * φ (cfiCosetRep R) = lam v := by rw [← map_mul]; exact hmem
      rw [hφδ] at hmul
      exact mul_right_cancel (hmul.trans (one_mul _).symm)
    · intro hd
      have hmem : d * cfiCosetRep R ∈ R.1 := by
        rw [hR]; change φ (d * cfiCosetRep R) = lam v
        rw [map_mul, hd, one_mul, hφδ]
      rw [hcos] at hmem
      obtain ⟨d', hd', heq⟩ := hmem
      exact mul_right_cancel heq ▸ hd'
  rw [hker]
  have hs0 : incSign H v (t 0) = 1 ∨ incSign H v (t 0) = -1 := by
    have hv := ht_mem 0
    rw [← H.mk_eq (t 0), Sym2.mem_iff] at hv
    rcases hv with h1 | h1
    · exact Or.inl (h1 ▸ incSign_tail H (t 0))
    · exact Or.inr (h1 ▸ incSign_head H (t 0))
  let e : φ.ker ≃ (Fin 2 → Γ) :=
    { toFun := fun a j ↦ a.1 j.succ
      invFun := fun b ↦
        let a0 : Γ := (b 0 ^ incSign H v (t 1) * b 1 ^ incSign H v (t 2))⁻¹ ^ incSign H v (t 0)
        ⟨@Fin.cons 2 (fun _ ↦ Γ) a0 b, by
          change ∏ j : Fin 3, (@Fin.cons 2 (fun _ ↦ Γ) a0 b j) ^ incSign H v (t j) = 1
          rw [Fin.prod_univ_three]
          have h2 : (@Fin.cons 2 (fun _ ↦ Γ) a0 b 2) = b 1 := rfl
          rw [h2]
          simp only [Fin.cons_zero, Fin.cons_one, a0, ← zpow_mul]
          have hsq : incSign H v (t 0) * incSign H v (t 0) = 1 := by
            rcases hs0 with h | h <;> simp [h]
          rw [hsq, zpow_one, mul_assoc, inv_mul_cancel]⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (funext fun j ↦ by
        fin_cases j
        · have hprod : a 0 ^ incSign H v (t 0) * (a 1 ^ incSign H v (t 1) *
              a 2 ^ incSign H v (t 2)) = 1 := by
            simpa [φ, Fin.prod_univ_three, mul_assoc] using ha
          have ha0 : a 0 ^ incSign H v (t 0) =
              (a 1 ^ incSign H v (t 1) * a 2 ^ incSign H v (t 2))⁻¹ :=
            eq_inv_of_mul_eq_one_left hprod
          change ((a 1 ^ incSign H v (t 1) * a 2 ^ incSign H v (t 2))⁻¹ ^ incSign H v (t 0)) = a 0
          rw [← ha0, ← zpow_mul]
          rcases hs0 with h | h <;> simp [h]
        · rfl
        · rfl)
      right_inv := fun b ↦ funext fun j ↦ by fin_cases j <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- **Theorem 6.3 (`thm:counterexampleSymmetricGroup`)**: For every `d ≥ 18` and every sublinear
function `k ∈ o(n)`, none of `ℤ`-affine `k`-consistency, `BLP+AIP`, `BA^k`, or `CLAP` solves
`CSP(Sym_d^[2])`. -/
theorem thm_counterexampleSymmetricGroup (d : ℕ) (hd : 18 ≤ d)
    (k : ℕ → ℕ) (hk : IsSublinear k) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) 2
    ¬ ZAffineSolves (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) k ∧
    ¬ BLPAIPSolves (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) ∧
    ¬ BAkSolves (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) k ∧
    ¬ CLAPSolves (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) := by
  classical
  dsimp only
  let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) 2
  have hd2 : 2 ≤ d := by omega
  -- Step 1: Extract the `3`-regular `2`-connected `c`-closed expander family from Lemmas 4.2 & 4.4.
  obtain ⟨V, instFV, G, hreg, h2conn, hexp, c₁, c₂, hc₁, _, hcardV⟩ := lem_existenceOfExpanders
  have hdeg3 : HasBoundedDegree G 3 := hasBoundedDegree_iff.mpr fun n v ↦ le_of_eq (hreg n v)
  obtain ⟨c, hc_fam⟩ := lem_expanderKeyProperty G h2conn hdeg3 hexp
  have hwc : IsWeaklyCClosedFamily G c := by
    obtain ⟨hc0, h2c, hcl⟩ := isCClosedFamily_iff.mp hc_fam
    exact isWeaklyCClosedFamily_iff.mpr ⟨hc0, h2c, fun _ ↦ 0,
      (isSublinear_iff (fun _ ↦ 0)).mpr fun ε hε ↦ ⟨0, fun n _ ↦ by
        simpa using mul_nonneg hε.le (Nat.cast_nonneg n)⟩,
      fun n ↦ by simpa using hcl n⟩
  have hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := (hcardV n).1
    nlinarith
  -- Step 2: Build sublinear lifted width `k_lift m := max 6 (3 * sup_{t ≤ 4 * m} k t)`.
  let k_sup : ℕ → ℕ := fun m ↦ max 2 ((Finset.range (4 * m + 1)).sup k)
  let k_lift : ℕ → ℕ := fun m ↦ 3 * k_sup m
  have hk_lift : IsSublinear k_lift := by
    have h := isSublinear_sup_scale hk 3 4 6
    have heq : k_lift = fun m ↦ max 6 (3 * (Finset.range (4 * m + 1)).sup k) := by
      funext m
      have hmul : ∀ x y : ℕ, 3 * max x y = max (3 * x) (3 * y) := fun x y ↦ by
        rcases le_total x y with h | h <;> simp [h]
      exact hmul 2 _
    rwa [heq]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  have hp3 : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  -- Step 3: Threshold `N` where Lemmas 4.7, 4.8, 4.10 and Corollary 4.13 hold for `ℤ_2` and `ℤ_3`.
  obtain ⟨N_rob2, hN_rob2⟩ := lem_robustly_consistent_for_all_small_contexts hwc hdeg3 hgrow hk_lift
    (Multiplicative (ZMod 2))
  obtain ⟨N_rob3, hN_rob3⟩ := lem_robustly_consistent_for_all_small_contexts hwc hdeg3 hgrow hk_lift
    (Multiplicative (ZMod 3))
  obtain ⟨N_kc2, hN_kc2⟩ := lem_robustlyConsistentSurviveKconsistency hwc hdeg3 hgrow hk_lift
    (Multiplicative (ZMod 2))
  obtain ⟨N_kc3, hN_kc3⟩ := lem_robustlyConsistentSurviveKconsistency hwc hdeg3 hgrow hk_lift
    (Multiplicative (ZMod 3))
  obtain ⟨N_p2, hN_p2⟩ := lem_group_csp_p_solution hwc hdeg3 hgrow hk_lift (p := 2)
    (Multiplicative (ZMod 2)) hp2
  obtain ⟨N_p3, hN_p3⟩ := lem_group_csp_p_solution hwc hdeg3 hgrow hk_lift (p := 3)
    (Multiplicative (ZMod 3)) hp3
  obtain ⟨N_fix2, hN_fix2⟩ := cor_group_csp_p_solution_with_fixed_assignment hc_fam hdeg3 hgrow
    hk_lift (p := 2) (Multiplicative (ZMod 2)) hp2
  obtain ⟨N_fix3, hN_fix3⟩ := cor_group_csp_p_solution_with_fixed_assignment hc_fam hdeg3 hgrow
    hk_lift (p := 3) (Multiplicative (ZMod 3)) hp3
  let n := max (max (max N_rob2 N_rob3) (max N_kc2 N_kc3))
    (max (max N_p2 N_p3) (max N_fix2 N_fix3))
  have hn_rob2 : N_rob2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn_rob3 : N_rob3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn_kc2 : N_kc2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_kc3 : N_kc3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_p2 : N_p2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hn_p3 : N_p3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hn_fix2 : N_fix2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn_fix3 : N_fix3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Step 4: Construct the unsatisfiable `ℤ_2` and `ℤ_3` Tseitin systems on `G n`.
  have hVne : Nonempty (V n) := Fintype.card_pos_iff.mp (by have := (hcardV n).1; nlinarith)
  let v₀ : V n := Classical.arbitrary (V n)
  obtain ⟨H⟩ := exists_graphOrientation (G n)
  let lam2 : V n → Multiplicative (ZMod 2) :=
    fun v ↦ if v = v₀ then Multiplicative.ofAdd 1 else 1
  let lam3 : V n → Multiplicative (ZMod 3) :=
    fun v ↦ if v = v₀ then Multiplicative.ofAdd 1 else 1
  let strB2 : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (G n).edgeSet :=
    tseitinStruct H lam2
  let strB3 : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (G n).edgeSet :=
    tseitinStruct H lam3
  have hdeg_n : ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by rw [hreg n v]; omega, le_of_eq (hreg n v)⟩
  have hconn_n : (G n).Connected :=
    (SimpleGraph.isVertexConnected_iff.mp (h2conn n)).2 (s := ∅) (by simp) |> fun hc0 ↦
      ⟨fun u w ↦ by
        obtain ⟨p⟩ := hc0 ⟨u, by simp⟩ ⟨w, by simp⟩
        exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩⟩
  let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
    cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
    cosetTemplate (Multiplicative (ZMod 3)) 3
  have hnotB2 : ¬ (let _ := strB2; let _ := cosetTemplate (Multiplicative (ZMod 2)) 3
      InCSP (CosetLang (Multiplicative (ZMod 2)) 3) (Multiplicative (ZMod 2)) (G n).edgeSet) := by
    have ht2 := tseitin_inCSP_iff H lam2 hconn_n hdeg_n
    dsimp only at ht2
    rw [ht2]
    have hprod : ∏ v : V n, lam2 v = Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [Finset.prod_eq_single v₀]
      · simp [lam2]
      · intro v _ hv; simp [lam2, hv]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    rw [hprod]
    intro h
    have := congrArg Multiplicative.toAdd h
    exact absurd this (by decide)
  have hnotB3 : ¬ (let _ := strB3; let _ := cosetTemplate (Multiplicative (ZMod 3)) 3
      InCSP (CosetLang (Multiplicative (ZMod 3)) 3) (Multiplicative (ZMod 3)) (G n).edgeSet) := by
    have ht3 := tseitin_inCSP_iff H lam3 hconn_n hdeg_n
    dsimp only at ht3
    rw [ht3]
    have hprod : ∏ v : V n, lam3 v = Multiplicative.ofAdd (1 : ZMod 3) := by
      rw [Finset.prod_eq_single v₀]
      · simp [lam3]
      · intro v _ hv; simp [lam3, hv]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    rw [hprod]
    intro h
    have := congrArg Multiplicative.toAdd h
    exact absurd this (by decide)
  -- Step 5: Build CFI graphs and `OR^ISO` with color class size `≤ 18 ≤ d`.
  let A2 := @cfiStructA (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2
  let B2 := @cfiStructB (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2
  let A3 := @cfiStructA (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3
  let B3 := @cfiStructB (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3
  have hcardZ2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  have hcardZ3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  have hdA2_9 : HasColorClassSizeLe A2 9 := by
    have hsub := card_cfiCosetSubgroup_tseitin H lam2 (hreg n)
    have h := (@lem_cfi_basics (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet strB2).1 9
      (by rw [Nat.card_eq_fintype_card, hcardZ2]; omega)
      (fun C ↦ by rw [hsub C, hcardZ2]; norm_num)
    exact h.1
  have hdB2_9 : HasColorClassSizeLe B2 9 := by
    have hsub := card_cfiCosetSubgroup_tseitin H lam2 (hreg n)
    have h := (@lem_cfi_basics (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet strB2).1 9
      (by rw [Nat.card_eq_fintype_card, hcardZ2]; omega)
      (fun C ↦ by rw [hsub C, hcardZ2]; norm_num)
    exact h.2
  have hdA3_9 : HasColorClassSizeLe A3 9 := by
    have hsub := card_cfiCosetSubgroup_tseitin H lam3 (hreg n)
    have h := (@lem_cfi_basics (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet strB3).1 9
      (by rw [Nat.card_eq_fintype_card, hcardZ3]; omega)
      (fun C ↦ by rw [hsub C, hcardZ3]; norm_num)
    exact h.1
  have hdB3_9 : HasColorClassSizeLe B3 9 := by
    have hsub := card_cfiCosetSubgroup_tseitin H lam3 (hreg n)
    have h := (@lem_cfi_basics (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet strB3).1 9
      (by rw [Nat.card_eq_fintype_card, hcardZ3]; omega)
      (fun C ↦ by rw [hsub C, hcardZ3]; norm_num)
    exact h.2
  let ColFam : Fin 2 → Type := fun
    | 0 => @CFIColor (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2
    | 1 => @CFIColor (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3
  let Fam0 : ∀ i : Fin 2, ColoredStruct (CFILang 3) (ColFam i) := fun
    | 0 => A2
    | 1 => A3
  let Fam1 : ∀ i : Fin 2, ColoredStruct (CFILang 3) (ColFam i) := fun
    | 0 => B2
    | 1 => B3
  have hfin0 : ∀ i : Fin 2, Finite (Fam0 i).carrier := fun i ↦ by
    fin_cases i
    · exact @instFiniteCFIVertA (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2
    · exact @instFiniteCFIVertA (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3
  have hfin1 : ∀ i : Fin 2, Finite (Fam1 i).carrier := fun i ↦ by
    fin_cases i
    · exact @instFiniteCFIVertB (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2
    · exact @instFiniteCFIVertB (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3
  have hszFam : ∀ i : Fin 2, SameColorSizes (Fam0 i) (Fam1 i) := fun i ↦ by
    fin_cases i
    · exact @cfiStruct_sameColorSizes (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2
    · exact @cfiStruct_sameColorSizes (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3
  let C0 := isoORStruct Fam0 Fam1 0
  let C1 := isoORStruct Fam0 Fam1 1
  have hORbasics := @lem_or_construction_basics (CFILang 3) inferInstance 2 (by omega)
    ColFam Fam0 Fam1 hfin0 hfin1 9
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
  have hdC0 : HasColorClassSizeLe C0 d := fun c ↦
    (hORbasics.2.1 c).trans (by norm_num; omega)
  let ColorSet := Σ i : Fin 2, ColFam i
  have hfinColFam : ∀ i : Fin 2, Finite (ColFam i) := fun i ↦ by
    fin_cases i
    · exact @instFiniteCFIColor (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2
    · exact @instFiniteCFIColor (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3
  have _ : Finite ColorSet := inferInstance
  let instFintypeCol : Fintype ColorSet := Fintype.ofFinite ColorSet
  have _ : Finite C0.carrier := @instFiniteIsoORStruct (CFILang 3) 2 ColFam Fam0 Fam1 hfin0 hfin1 0
  have _ : Finite C1.carrier := @instFiniteIsoORStruct (CFILang 3) 2 ColFam Fam0 Fam1 hfin0 hfin1 1
  let strL : (CosetLang (Equiv.Perm (Fin d)) 2).Structure ColorSet :=
    isoCosetSystem C0 C1 d 2 hd2 (by omega) hdC0
  -- Step 6: `L` is a NO-instance (`¬ InCSP`).
  have harCFI : ∀ m, 2 < m → IsEmpty ((CFILang 3).Relations m) := fun m hm ↦ by
    match m, hm with | 0, _ | 1, _ | 2, _ => omega | m + 3, _ => exact inferInstance
  have harSeq : ∀ m, 2 < m → IsEmpty ((SeqLang (CFILang 3)).Relations m) :=
    seqLang_empty_gt le_rfl harCFI
  have hnotL : ¬ InCSP (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) ColorSet := by
    have hcorr := lem_iso_system_correct C0 C1 d 2 hd2 (by decide) harSeq hdC0
    dsimp only at hcorr
    rw [hcorr, hORbasics.1]
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hnotB2
        ((@lem_cfi_basics (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet strB2).2.2.mp hi)
    · exact hnotB3
        ((@lem_cfi_basics (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet strB3).2.2.mp hi)
  -- Step 7: Bound `|ColorSet| ≤ 4 * |E(G n)|`, so `k(|ColorSet|) ≤ k_sup(|E(G n)|)`
  -- and `2 ≤ k_sup`.
  have hE_ge_V : Fintype.card (V n) ≤ (G n).edgeFinset.card := by
    have hsum := (G n).sum_degrees_eq_twice_card_edges
    have h3 : ∑ v : V n, (G n).degree v = 3 * Fintype.card (V n) := by
      rw [Finset.sum_congr rfl fun v _ ↦ by convert hreg n v]
      simp [mul_comm]
    omega
  have hcardCol_le : Fintype.card ColorSet ≤ 4 * (G n).edgeFinset.card := by
    have hfinCoset : ∀ (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ),
        Finite (Σ k, (CosetLang Γ r).Relations k) := fun Γ _ _ r ↦ by
      let f : (Σ k, (CosetLang Γ r).Relations k) → (Σ k : Fin (r + 1), Set (Fin k.1 → Γ)) :=
        fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
      exact Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ by
        have hk : k₁ = k₂ := congrArg (fun s ↦ s.1.1) h
        subst hk
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
    have hfinCon : ∀ (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ) (B : Type) [Finite B]
        (str : (CosetLang Γ r).Structure B), Finite (@CosetConstraint Γ _ r B str) := by
      intro Γ _ _ r B _ str
      let _ : Finite (Σ k, (CosetLang Γ r).Relations k) := hfinCoset Γ r
      let _ := str
      let f : @CosetConstraint Γ _ r B str →
          Σ p : (Σ k, (CosetLang Γ r).Relations k), (Fin p.1 → B) :=
        fun ⟨k, R, t⟩ ↦ ⟨⟨k, R⟩, t.1⟩
      exact Finite.of_injective f fun ⟨k₁, R₁, t₁⟩ ⟨k₂, R₂, t₂⟩ h ↦ by
        have hp := Sigma.mk.inj_iff.mp h
        have hk := Sigma.mk.inj_iff.mp hp.1
        cases hk.1
        cases eq_of_heq hk.2
        cases Subtype.ext (eq_of_heq hp.2)
        rfl
    have hfinCon2 : Finite (@CosetConstraint (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2) :=
      hfinCon _ 3 _ strB2
    have hfinCon3 : Finite (@CosetConstraint (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3) :=
      hfinCon _ 3 _ strB3
    have hcard_edge : Nat.card (G n).edgeSet = (G n).edgeFinset.card := by
      let eE : (G n).edgeSet ≃ (G n).edgeFinset :=
        { toFun := fun e ↦ ⟨e.1, (G n).mem_edgeFinset.mpr e.2⟩
          invFun := fun e ↦ ⟨e.1, (G n).mem_edgeFinset.mp e.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eE, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hC2 : Nat.card (ColFam 0) ≤ 2 * (G n).edgeFinset.card := by
      change Nat.card ((G n).edgeSet ⊕ @CosetConstraint (Multiplicative (ZMod 2)) _ 3
        (G n).edgeSet strB2) ≤ 2 * (G n).edgeFinset.card
      let _ : Fintype (G n).edgeSet := Fintype.ofFinite _
      let _ : Fintype (@CosetConstraint (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2) :=
        Fintype.ofFinite _
      rw [Nat.card_sum, hcard_edge]
      have h2 := card_cosetConstraint_tseitin_le H lam2
      dsimp only at h2
      omega
    have hC3 : Nat.card (ColFam 1) ≤ 2 * (G n).edgeFinset.card := by
      change Nat.card ((G n).edgeSet ⊕ @CosetConstraint (Multiplicative (ZMod 3)) _ 3
        (G n).edgeSet strB3) ≤ 2 * (G n).edgeFinset.card
      let _ : Fintype (G n).edgeSet := Fintype.ofFinite _
      let _ : Fintype (@CosetConstraint (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3) :=
        Fintype.ofFinite _
      rw [Nat.card_sum, hcard_edge]
      have h2 := card_cosetConstraint_tseitin_le H lam3
      dsimp only at h2
      omega
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Σ i : Fin 2, ColFam i) ≤ 4 * (G n).edgeFinset.card
    rw [Nat.card_sigma, Fin.sum_univ_two]
    omega
  let K := k_sup (G n).edgeFinset.card
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hk_le_K : k (Fintype.card ColorSet) ≤ K :=
    (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcardCol_le))).trans
      (le_max_right 2 _)
  -- Step 8: Lift `2`-solution and `3`-solution of width `K` to `L` (Lemmas 4.10, 6.7, 6.9).
  obtain ⟨Φ2, hΦ2_p, hΦ2_zero, hΦ2_pos⟩ := hN_p2 n hn_p2 H lam2
  obtain ⟨Φ3, hΦ3_p, hΦ3_zero, hΦ3_pos⟩ := hN_p3 n hn_p3 H lam3
  have hdA2_d : HasColorClassSizeLe A2 d := fun c ↦ (hdA2_9 c).trans (by omega)
  have hdA3_d : HasColorClassSizeLe A3 d := fun c ↦ (hdA3_9 c).trans (by omega)
  have hΦ2_p' : let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (G n).edgeSet := strB2
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate _ 3
      let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofFinite _
      IsPSolution 2 (widthKSystem (CosetLang (Multiplicative (ZMod 2)) 3) (G n).edgeSet
        (Multiplicative (ZMod 2)) (3 * K)) Φ2 := by
    convert hΦ2_p
  have hΦ3_p' : let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (G n).edgeSet := strB3
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate _ 3
      let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofFinite _
      IsPSolution 3 (widthKSystem (CosetLang (Multiplicative (ZMod 3)) 3) (G n).edgeSet
        (Multiplicative (ZMod 3)) (3 * K)) Φ3 := by
    convert hΦ3_p
  obtain ⟨Ψ2_cfi, hΨ2_cfi_p, hΨ2_cfi_eq, hΨ2_cfi_zero⟩ :=
    @lem_cfi_p_solution (Multiplicative (ZMod 2)) _ _ 3 (by decide) (G n).edgeSet _ strB2
      d K 2 hd2 hdA2_d Φ2 hΦ2_p'
  obtain ⟨Ψ3_cfi, hΨ3_cfi_p, hΨ3_cfi_eq, hΨ3_cfi_zero⟩ :=
    @lem_cfi_p_solution (Multiplicative (ZMod 3)) _ _ 3 (by decide) (G n).edgeSet _ strB3
      d K 3 hd2 hdA3_d Φ3 hΦ3_p'
  obtain ⟨Ψ2, hΨ2_p, hΨ2_eq, hΨ2_zero⟩ :=
    @lem_or_construction_p_solution (CFILang 3) inferInstance inferInstance 2 (by decide)
      ColFam Fam0 Fam1 hfin0 hfin1 d 2 K 2 hd2 le_rfl harCFI hszFam hdC0 0 Ψ2_cfi hΨ2_cfi_p
  obtain ⟨Ψ3, hΨ3_p, hΨ3_eq, hΨ3_zero⟩ :=
    @lem_or_construction_p_solution (CFILang 3) inferInstance inferInstance 2 (by decide)
      ColFam Fam0 Fam1 hfin0 hfin1 d 2 K 3 hd2 le_rfl harCFI hszFam hdC0 1 Ψ3_cfi hΨ3_cfi_p
  -- Define lifted robustly consistent predicate on `L`.
  let IsLiftRob : ∀ (X : {Z : Finset ColorSet // Z.card ≤ K}),
      PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet) (A := Equiv.Perm (Fin d)) X.1 →
      Prop := fun X g ↦
    (∃ f : @PartialHom (CosetLang (Multiplicative (ZMod 2)) 3) (G n).edgeSet
        (Multiplicative (ZMod 2)) strB2 (cosetTemplate _ 3)
        (@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 (isoORProjColors 0 X.1)),
      IsRobustlyConsistent H lam2 f ∧
      @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
        ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 0 X.1
        (@cfiLiftPartialHom (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2 d hd2 hdA2_d
          (isoORProjColors 0 X.1) f) = g) ∨
    (∃ f : @PartialHom (CosetLang (Multiplicative (ZMod 3)) 3) (G n).edgeSet
        (Multiplicative (ZMod 3)) strB3 (cosetTemplate _ 3)
        (@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 (isoORProjColors 1 X.1)),
      IsRobustlyConsistent H lam3 f ∧
      @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
        ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 1 X.1
        (@cfiLiftPartialHom (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3 d hd2 hdA3_d
          (isoORProjColors 1 X.1) f) = g)
  have hΨ2_supp : ∀ X g, ¬ IsLiftRob X g → Ψ2 ⟨X, g⟩ = 0 := by
    intro X g hnot
    by_cases h1 : ∃ f_or,
        @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
          ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 0 X.1 f_or = g
    · obtain ⟨f_or, rfl⟩ := h1
      rw [hΨ2_eq X f_or]
      let X0 : {Z : Finset (ColFam 0) // Z.card ≤ K} :=
        ⟨isoORProjColors 0 X.1, (card_isoORProjColors_le 0 X.1).trans X.2⟩
      by_cases h2 : ∃ f,
          @cfiLiftPartialHom (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2 d hd2 hdA2_d
            X0.1 f = f_or
      · obtain ⟨f, rfl⟩ := h2
        rw [hΨ2_cfi_eq X0 f]
        let S0 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
          ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 X0.1,
            (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
              strB2 X0.1).trans (Nat.mul_le_mul_left 3 X0.2)⟩
        exact hΦ2_zero S0 f (fun hrob ↦ hnot (Or.inl ⟨f, hrob, rfl⟩))
      · exact hΨ2_cfi_zero X0 f_or h2
    · exact hΨ2_zero X g h1
  have hΨ3_supp : ∀ X g, ¬ IsLiftRob X g → Ψ3 ⟨X, g⟩ = 0 := by
    intro X g hnot
    by_cases h1 : ∃ f_or,
        @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
          ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 1 X.1 f_or = g
    · obtain ⟨f_or, rfl⟩ := h1
      rw [hΨ3_eq X f_or]
      let X1 : {Z : Finset (ColFam 1) // Z.card ≤ K} :=
        ⟨isoORProjColors 1 X.1, (card_isoORProjColors_le 1 X.1).trans X.2⟩
      by_cases h2 : ∃ f,
          @cfiLiftPartialHom (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3 d hd2 hdA3_d
            X1.1 f = f_or
      · obtain ⟨f, rfl⟩ := h2
        rw [hΨ3_cfi_eq X1 f]
        let S1 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
          ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 X1.1,
            (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
              strB3 X1.1).trans (Nat.mul_le_mul_left 3 X1.2)⟩
        exact hΦ3_zero S1 f (fun hrob ↦ hnot (Or.inr ⟨f, hrob, rfl⟩))
      · exact hΨ3_cfi_zero X1 f_or h2
    · exact hΨ3_zero X g h1
  have hΨ2_nn : ∀ v, 0 ≤ Ψ2 v := fun ⟨X, g⟩ ↦ by
    by_cases h1 : ∃ f_or,
        @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
          ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 0 X.1 f_or = g
    · obtain ⟨f_or, rfl⟩ := h1
      rw [hΨ2_eq X f_or]
      let X0 : {Z : Finset (ColFam 0) // Z.card ≤ K} :=
        ⟨isoORProjColors 0 X.1, (card_isoORProjColors_le 0 X.1).trans X.2⟩
      by_cases h2 : ∃ f,
          @cfiLiftPartialHom (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2 d hd2 hdA2_d
            X0.1 f = f_or
      · obtain ⟨f, rfl⟩ := h2
        rw [hΨ2_cfi_eq X0 f]
        let S0 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
          ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 X0.1,
            (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
              strB2 X0.1).trans (Nat.mul_le_mul_left 3 X0.2)⟩
        by_cases hr : IsRobustlyConsistent H lam2 f
        · obtain ⟨ℓ, hℓ⟩ := hΦ2_pos S0 f hr
          rw [hℓ]; positivity
        · rw [hΦ2_zero S0 f hr]
      · rw [hΨ2_cfi_zero X0 f_or h2]
    · rw [hΨ2_zero X g h1]
  have hΨ3_nn : ∀ v, 0 ≤ Ψ3 v := fun ⟨X, g⟩ ↦ by
    by_cases h1 : ∃ f_or,
        @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
          ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 1 X.1 f_or = g
    · obtain ⟨f_or, rfl⟩ := h1
      rw [hΨ3_eq X f_or]
      let X1 : {Z : Finset (ColFam 1) // Z.card ≤ K} :=
        ⟨isoORProjColors 1 X.1, (card_isoORProjColors_le 1 X.1).trans X.2⟩
      by_cases h2 : ∃ f,
          @cfiLiftPartialHom (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3 d hd2 hdA3_d
            X1.1 f = f_or
      · obtain ⟨f, rfl⟩ := h2
        rw [hΨ3_cfi_eq X1 f]
        let S1 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
          ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 X1.1,
            (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
              strB3 X1.1).trans (Nat.mul_le_mul_left 3 X1.2)⟩
        by_cases hr : IsRobustlyConsistent H lam3 f
        · obtain ⟨ℓ, hℓ⟩ := hΦ3_pos S1 f hr
          rw [hℓ]; positivity
        · rw [hΦ3_zero S1 f hr]
      · rw [hΨ3_cfi_zero X1 f_or h2]
    · rw [hΨ3_zero X g h1]
  have havg_pos :
      ∀ X g, IsLiftRob X g → 0 < (1 / 2 : ℚ) * Ψ2 ⟨X, g⟩ + (1 / 2 : ℚ) * Ψ3 ⟨X, g⟩ := by
    intro X g hrob
    rcases hrob with ⟨f, hf, hgf⟩ | ⟨f, hf, hgf⟩
    · let X0 : {Z : Finset (ColFam 0) // Z.card ≤ K} :=
        ⟨isoORProjColors 0 X.1, (card_isoORProjColors_le 0 X.1).trans X.2⟩
      let S0 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
        ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 X0.1,
          (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
            strB2 X0.1).trans (Nat.mul_le_mul_left 3 X0.2)⟩
      have h2 : 0 < Ψ2 ⟨X, g⟩ := by
        rw [← hgf, hΨ2_eq X, hΨ2_cfi_eq X0 f]
        obtain ⟨ℓ, hℓ⟩ := hΦ2_pos S0 f hf
        rw [hℓ]; positivity
      have h3 : 0 ≤ Ψ3 ⟨X, g⟩ := hΨ3_nn ⟨X, g⟩
      linarith
    · let X1 : {Z : Finset (ColFam 1) // Z.card ≤ K} :=
        ⟨isoORProjColors 1 X.1, (card_isoORProjColors_le 1 X.1).trans X.2⟩
      let S1 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
        ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 X1.1,
          (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
            strB3 X1.1).trans (Nat.mul_le_mul_left 3 X1.2)⟩
      have h3 : 0 < Ψ3 ⟨X, g⟩ := by
        rw [← hgf, hΨ3_eq X, hΨ3_cfi_eq X1 f]
        obtain ⟨ℓ, hℓ⟩ := hΦ3_pos S1 f hf
        rw [hℓ]; positivity
      have h2 : 0 ≤ Ψ2 ⟨X, g⟩ := hΨ2_nn ⟨X, g⟩
      linarith
  -- Combine `Ψ2` and `Ψ3` via Lemma 2.3 (`lem_p_q_solution_implies_integral`).
  obtain ⟨ΞK, hΞK_int_sol, hΞK_zero⟩ := lem_p_q_solution_implies_integral
    (by decide : Nat.Coprime 2 3) hΨ2_p hΨ3_p
  obtain ⟨hΞK_sol, hΞK_int⟩ := isIntegralSolution_iff.mp hΞK_int_sol
  have hΞK_w : IsWidthKSolution K ΞK := (isSolution_widthKSystem_iff K ΞK).mp hΞK_sol
  have hΞK_supp : ∀ X g, ¬ IsLiftRob X g → ΞK ⟨X, g⟩ = 0 := fun X g hnot ↦
    hΞK_zero ⟨X, g⟩ (hΨ2_supp X g hnot) (hΨ3_supp X g hnot)
  -- Average `Ψ_avg = (1/2) Ψ2 + (1/2) Ψ3` is a nonnegative width-`K` solution positive on
  -- `IsLiftRob`.
  let Ψ_avg : CSPVar (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) K → ℚ :=
    fun v ↦ (1 / 2 : ℚ) * Ψ2 v + (1 / 2 : ℚ) * Ψ3 v
  have hΨ_avg_w : IsWidthKSolution K Ψ_avg :=
    (isSolution_widthKSystem_iff K Ψ_avg).mp
      ((isPSolution_iff.mp hΨ2_p).1.affine_comb (isPSolution_iff.mp hΨ3_p).1 (by norm_num))
  have hΨ_avg_nn : ∀ v, 0 ≤ Ψ_avg v := fun v ↦ by
    have h2 := hΨ2_nn v; have h3 := hΨ3_nn v; dsimp only [Ψ_avg]; linarith
  -- Every `IsLiftRob` partial homomorphism survives `K`-consistency (Lemmas 4.8, 6.8, 6.10).
  have hrob_kc : ∀ X g, IsLiftRob X g →
      g ∈ kConsistency (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) K X := by
    intro X g hrob
    rcases hrob with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · let X0 : {Z : Finset (ColFam 0) // Z.card ≤ K} :=
        ⟨isoORProjColors 0 X.1, (card_isoORProjColors_le 0 X.1).trans X.2⟩
      have hkc2 := hN_kc2 n hn_kc2 H lam2
        ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 X0.1,
          (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
            strB2 X0.1).trans (Nat.mul_le_mul_left 3 X0.2)⟩ f hf
      exact @lem_or_construction_k_consistency (CFILang 3) inferInstance inferInstance 2 (by decide)
        ColFam Fam0 Fam1 hfin0 hfin1 d 2 K hd2 le_rfl harCFI hszFam hdC0 0 X _
        (@lem_cfi_k_consistency (Multiplicative (ZMod 2)) _ _ 3 (by decide) (G n).edgeSet _ strB2
          d K hd2 hdA2_d X0 f hkc2)
    · let X1 : {Z : Finset (ColFam 1) // Z.card ≤ K} :=
        ⟨isoORProjColors 1 X.1, (card_isoORProjColors_le 1 X.1).trans X.2⟩
      have hkc3 := hN_kc3 n hn_kc3 H lam3
        ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 X1.1,
          (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
            strB3 X1.1).trans (Nat.mul_le_mul_left 3 X1.2)⟩ f hf
      exact @lem_or_construction_k_consistency (CFILang 3) inferInstance inferInstance 2 (by decide)
        ColFam Fam0 Fam1 hfin0 hfin1 d 2 K hd2 le_rfl harCFI hszFam hdC0 1 X _
        (@lem_cfi_k_consistency (Multiplicative (ZMod 3)) _ _ 3 (by decide) (G n).edgeSet _ strB3
          d K hd2 hdA3_d X1 f hkc3)
  have _ : Finite (Σ r, (CosetLang (Equiv.Perm (Fin d)) 2).Relations r) := by
    let f : (Σ r, (CosetLang (Equiv.Perm (Fin d)) 2).Relations r) →
        (Σ r : Fin 3, Set (Fin r.1 → Equiv.Perm (Fin d))) :=
      fun ⟨r, R⟩ ↦ ⟨⟨r, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
    exact Finite.of_injective f fun ⟨r₁, R₁⟩ ⟨r₂, R₂⟩ h ↦ by
      have hr : r₁ = r₂ := congrArg (fun s ↦ s.1.1) h
      subst hr
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
  -- Build IP/BLP/AIP solutions at width `K` (`2 ≤ K`).
  have harK : ∀ {r : ℕ}, Nonempty ((CosetLang (Equiv.Perm (Fin d)) 2).Relations r) → r ≤ K :=
    fun ⟨R⟩ ↦ R.2.2.1.trans hK2
  have hBLP_K : IsBLPSolution K (ipOfWidthK harK Ψ_avg) :=
    (lem_cspiso_implies_aip harK hΨ_avg_w).2.1 hΨ_avg_nn
  have hAIP_K : IsAIPSolution K (ipOfWidthK harK ΞK) :=
    (lem_cspiso_implies_aip harK hΞK_w).2.2 hΞK_int
  have hsupp_IP_K :
      ∀ x : IPVar (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) K,
        ipOfWidthK harK Ψ_avg x = 0 → ipOfWidthK harK ΞK x = 0 := by
    intro x hx
    cases x with
    | lam X f =>
      by_cases hp : ∃ p : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
          (A := Equiv.Perm (Fin d)) X.1,
          (p : X.1 → Equiv.Perm (Fin d)) = f
      · obtain ⟨p, rfl⟩ := hp
        rw [ipOfWidthK_lam_of_hom] at hx ⊢
        exact hΞK_supp X p (fun hrob ↦ ne_of_gt (havg_pos X p hrob) hx)
      · exact ipOfWidthK_lam_of_not_hom harK ΞK X f hp
    | mu R b a =>
      let _ : DecidableEq ColorSet := Classical.decEq ColorSet
      by_cases hp : ∃ p : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
          (A := Equiv.Perm (Fin d)) (Finset.univ.image b.1),
          ∀ j, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j
      · obtain ⟨p, hp⟩ := hp
        rw [ipOfWidthK_mu_of_hom harK Ψ_avg R b a p hp] at hx
        rw [ipOfWidthK_mu_of_hom harK ΞK R b a p hp]
        exact hΞK_supp ⟨Finset.univ.image b.1, _⟩ p
          (fun hrob ↦ ne_of_gt (havg_pos ⟨Finset.univ.image b.1, _⟩ p hrob) hx)
      · exact ipOfWidthK_mu_of_not_hom harK ΞK R b a hp
  -- Helper: `BA^m` accepts `ColorSet` for any `m ≤ K`.
  have hBA_m : ∀ {m : ℕ} (hm : m ≤ K),
      BAkAccepts (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) ColorSet m := by
    intro m hm
    have hBLP_m : IsBLPSolution m (restrictIPVar hm (ipOfWidthK harK Ψ_avg)) :=
      isBLPSolution_restrict hm (by omega) hBLP_K
    have hAIP_m : IsAIPSolution m (restrictIPVar hm (ipOfWidthK harK ΞK)) :=
      isAIPSolution_restrict hm (by omega) hAIP_K
    obtain ⟨Φ_rip, hΦ_rip⟩ := (exists_relativeInteriorPoint_iff
      (extra := fun _ : IPVar (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
        (Equiv.Perm (Fin d)) m → ℚ ↦ True) (fun _ _ _ _ _ _ ↦ trivial)).mpr ⟨_, hBLP_m, trivial⟩
    rw [bakAccepts_iff, bakAcceptsWith_iff]
    refine ⟨Φ_rip, hΦ_rip, restrictIPVar hm (ipOfWidthK harK ΞK), hAIP_m, trivial, fun x hx ↦ ?_⟩
    have h0 : restrictIPVar hm (ipOfWidthK harK Ψ_avg) x = 0 := by
      by_contra hne
      exact (((isRelativeInteriorPoint_iff.mp hΦ_rip).2.2 x).mp ⟨_, hBLP_m, trivial, hne⟩) hx
    cases x with
    | lam X f => exact hsupp_IP_K (.lam ⟨X.1, X.2.trans hm⟩ f) h0
    | mu R b a => exact hsupp_IP_K (.mu R b a) h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `¬ ZAffineSolves ... k`
    intro hsol
    apply hnotL
    apply (zAffineSolves_iff.mp hsol ColorSet).mp
    rw [zAffineAccepts_iff]
    let kn := k (Fintype.card ColorSet)
    let Ξk : CSPVar (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) kn → ℚ :=
      fun ⟨X, g⟩ ↦ ΞK ⟨⟨X.1, X.2.trans hk_le_K⟩, g⟩
    have hΞk_w : IsWidthKSolution kn Ξk := by
      rw [isWidthKSolution_iff]
      refine ⟨fun X hX x hx g ↦
        (isWidthKSolution_iff.mp hΞK_w).1 X (hX.trans hk_le_K) x hx g,
        (isWidthKSolution_iff.mp hΞK_w).2⟩
    have hΞk_supp : ∀ (X : {Z : Finset ColorSet // Z.card ≤ kn}) g,
        g ∉ kConsistency (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) kn X →
        Ξk ⟨X, g⟩ = 0 := by
      intro X g hg
      have hkc_le : ∀ (Y : {Z : Finset ColorSet // Z.card ≤ kn}),
          kConsistency (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) K
            ⟨Y.1, Y.2.trans hk_le_K⟩ ⊆
          kConsistency (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) kn Y := by
        let κ' : KConsistencyFamily (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
            (Equiv.Perm (Fin d)) kn :=
          fun Y ↦ kConsistency _ ColorSet _ K ⟨Y.1, Y.2.trans hk_le_K⟩
        have hκ' : IsKConsistent κ' := by
          obtain ⟨hforth, hdown⟩ := isKConsistent_iff.mp (isKConsistent_kConsistency
            (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) K)
          exact isKConsistent_iff.mpr
            ⟨fun X₁ Y₁ hYX f hf ↦ hforth ⟨X₁.1, X₁.2.trans hk_le_K⟩ ⟨Y₁.1, Y₁.2.trans hk_le_K⟩
              hYX f hf,
             fun X₁ Y₁ hYX f hf ↦ hdown ⟨X₁.1, X₁.2.trans hk_le_K⟩ ⟨Y₁.1, Y₁.2.trans hk_le_K⟩
              hYX f hf⟩
        exact fun Y ↦ le_kConsistency_of_isKConsistent hκ' Y
      exact hΞK_supp ⟨X.1, X.2.trans hk_le_K⟩ g
        (fun hrob ↦ hg (hkc_le X (hrob_kc ⟨X.1, X.2.trans hk_le_K⟩ g hrob)))
    obtain ⟨z, hz, _⟩ := isZAffineSolution_of_widthKSolution hΞk_w
      (fun v ↦ hΞK_int ⟨⟨v.1.1, v.1.2.trans hk_le_K⟩, v.2⟩) hΞk_supp
    exact ⟨z, hz⟩
  · -- (2) `¬ BLPAIPSolves`
    intro hsol
    exact hnotL ((blpAIPSolves_iff.mp hsol ColorSet).mp (hBA_m (by omega)))
  · -- (3) `¬ BAkSolves ... k`
    intro hsol
    exact hnotL ((bakSolves_iff.mp hsol ColorSet).mp (hBA_m hk_le_K))
  · -- (4) `¬ CLAPSolves` (via Lemma 5.6 `lem_clap_iff_weak` and `CLAP'`).
    intro hsol
    rw [lem_clap_iff_weak] at hsol
    apply hnotL
    apply (clapPrimeSolves_iff.mp hsol ColorSet).mp
    -- Define stable `CLAP` family `S_rob` of tuples realized by `IsLiftRob` partial homs.
    let _ : DecidableEq ColorSet := Classical.decEq ColorSet
    let S_rob : CLAPFamily (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet (Equiv.Perm (Fin d)) :=
      fun {r} R b ↦ {a | ∃ p : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
          (A := Equiv.Perm (Fin d)) (Finset.univ.image b.1),
        (∀ j : Fin r, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j) ∧
        IsLiftRob ⟨Finset.univ.image b.1, Finset.card_image_le.trans
          (by simpa using R.2.2.1.trans hK2)⟩ p}
    -- Show `S_rob` is `CLAP`-stable using Corollary 4.13 (`hN_fix2`, `hN_fix3`).
    have hS_stable : IsCLAPStable S_rob := by
      rw [isCLAPStable_iff]
      intro r R b a ⟨p, hp, hprob⟩
      let Xb : {Z : Finset ColorSet // Z.card ≤ K} :=
        ⟨Finset.univ.image b.1, Finset.card_image_le.trans (by simpa using R.2.2.1.trans hK2)⟩
      have hlift_fix : ∃ Ψ : CSPVar (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
            (Equiv.Perm (Fin d)) K → ℚ,
          IsWidthKSolution K Ψ ∧ (∀ v, 0 ≤ Ψ v) ∧ Ψ ⟨Xb, p⟩ = 1 ∧
          (∀ X g, ¬ IsLiftRob X g → Ψ ⟨X, g⟩ = 0) := by
        rcases hprob with ⟨f, hf, hp_eq⟩ | ⟨f, hf, hp_eq⟩
        · obtain ⟨Φf, hΦf_p, hΦf_zero, hΦf_1, _⟩ := hN_fix2 n hn_fix2 H lam2
            ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2
              (isoORProjColors 0 Xb.1),
              (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
                strB2 _).trans (Nat.mul_le_mul_left 3 ((card_isoORProjColors_le 0 Xb.1).trans
                  Xb.2))⟩ f hf
          have hΦf_p' : let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (G n).edgeSet :=
                strB2
              let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
                cosetTemplate _ 3
              let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofFinite _
              IsPSolution 2 (widthKSystem (CosetLang (Multiplicative (ZMod 2)) 3) (G n).edgeSet
                (Multiplicative (ZMod 2)) (3 * K)) Φf := by
            convert hΦf_p
          obtain ⟨Ψf_cfi, hΨf_cfi_p, hΨf_cfi_eq, hΨf_cfi_zero⟩ :=
            @lem_cfi_p_solution (Multiplicative (ZMod 2)) _ _ 3 (by decide) (G n).edgeSet _ strB2
              d K 2 hd2 hdA2_d Φf hΦf_p'
          obtain ⟨Ψf, hΨf_p, hΨf_eq, hΨf_zero⟩ :=
            @lem_or_construction_p_solution (CFILang 3) inferInstance inferInstance 2 (by decide)
              ColFam Fam0 Fam1 hfin0 hfin1 d 2 K 2 hd2 le_rfl harCFI hszFam hdC0 0
              Ψf_cfi hΨf_cfi_p
          have hΨf_nn : ∀ v, 0 ≤ Ψf v := fun v ↦ by
            rcases (isPSolution_iff.mp hΨf_p).2 v with h0 | ⟨z, hz⟩
            · rw [h0]
            · rw [hz]; positivity
          refine ⟨Ψf, (isSolution_widthKSystem_iff K Ψf).mp (isPSolution_iff.mp hΨf_p).1,
            hΨf_nn, ?_, ?_⟩
          · rw [← hp_eq, hΨf_eq, hΨf_cfi_eq, hΦf_1]
          · intro X g hnot
            by_cases h1 : ∃ f_or,
                @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
                  ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 0 X.1 f_or = g
            · obtain ⟨f_or, rfl⟩ := h1
              rw [hΨf_eq X f_or]
              let X0 : {Z : Finset (ColFam 0) // Z.card ≤ K} :=
                ⟨isoORProjColors 0 X.1, (card_isoORProjColors_le 0 X.1).trans X.2⟩
              by_cases h2 : ∃ f',
                  @cfiLiftPartialHom (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2 d hd2
                    hdA2_d X0.1 f' = f_or
              · obtain ⟨f', rfl⟩ := h2
                rw [hΨf_cfi_eq X0 f']
                let S0 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
                  ⟨@cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 X0.1,
                    (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by decide) (G n).edgeSet
                      strB2 X0.1).trans (Nat.mul_le_mul_left 3 X0.2)⟩
                exact hΦf_zero S0 f' (fun hrob ↦ hnot (Or.inl ⟨f', hrob, rfl⟩))
              · exact hΨf_cfi_zero X0 f_or h2
            · exact hΨf_zero X g h1
        · obtain ⟨Φf, hΦf_p, hΦf_zero, hΦf_1, _⟩ := hN_fix3 n hn_fix3 H lam3
            ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3
              (isoORProjColors 1 Xb.1),
              (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
                strB3 _).trans (Nat.mul_le_mul_left 3 ((card_isoORProjColors_le 1 Xb.1).trans
                  Xb.2))⟩ f hf
          have hΦf_p' : let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (G n).edgeSet :=
                strB3
              let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
                cosetTemplate _ 3
              let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofFinite _
              IsPSolution 3 (widthKSystem (CosetLang (Multiplicative (ZMod 3)) 3) (G n).edgeSet
                (Multiplicative (ZMod 3)) (3 * K)) Φf := by
            convert hΦf_p
          obtain ⟨Ψf_cfi, hΨf_cfi_p, hΨf_cfi_eq, hΨf_cfi_zero⟩ :=
            @lem_cfi_p_solution (Multiplicative (ZMod 3)) _ _ 3 (by decide) (G n).edgeSet _ strB3
              d K 3 hd2 hdA3_d Φf hΦf_p'
          obtain ⟨Ψf, hΨf_p, hΨf_eq, hΨf_zero⟩ :=
            @lem_or_construction_p_solution (CFILang 3) inferInstance inferInstance 2 (by decide)
              ColFam Fam0 Fam1 hfin0 hfin1 d 2 K 3 hd2 le_rfl harCFI hszFam hdC0 1
              Ψf_cfi hΨf_cfi_p
          have hΨf_nn : ∀ v, 0 ≤ Ψf v := fun v ↦ by
            rcases (isPSolution_iff.mp hΨf_p).2 v with h0 | ⟨z, hz⟩
            · rw [h0]
            · rw [hz]; positivity
          refine ⟨Ψf, (isSolution_widthKSystem_iff K Ψf).mp (isPSolution_iff.mp hΨf_p).1,
            hΨf_nn, ?_, ?_⟩
          · rw [← hp_eq, hΨf_eq, hΨf_cfi_eq, hΦf_1]
          · intro X g hnot
            by_cases h1 : ∃ f_or,
                @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by decide)
                  ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 1 X.1 f_or = g
            · obtain ⟨f_or, rfl⟩ := h1
              rw [hΨf_eq X f_or]
              let X1 : {Z : Finset (ColFam 1) // Z.card ≤ K} :=
                ⟨isoORProjColors 1 X.1, (card_isoORProjColors_le 1 X.1).trans X.2⟩
              by_cases h2 : ∃ f',
                  @cfiLiftPartialHom (Multiplicative (ZMod 3)) _ _ 3 (G n).edgeSet _ strB3 d hd2
                    hdA3_d X1.1 f' = f_or
              · obtain ⟨f', rfl⟩ := h2
                rw [hΨf_cfi_eq X1 f']
                let S1 : {Z : Finset (G n).edgeSet // Z.card ≤ k_lift (G n).edgeFinset.card} :=
                  ⟨@cfiVarSupport (Multiplicative (ZMod 3)) _ 3 (G n).edgeSet strB3 X1.1,
                    (@card_cfiVarSupport_le (Multiplicative (ZMod 3)) _ 3 (by decide) (G n).edgeSet
                      strB3 X1.1).trans (Nat.mul_le_mul_left 3 X1.2)⟩
                exact hΦf_zero S1 f' (fun hrob ↦ hnot (Or.inr ⟨f', hrob, rfl⟩))
              · exact hΨf_cfi_zero X1 f_or h2
            · exact hΨf_zero X g h1
      obtain ⟨Ψf, hΨf_w, hΨf_nn, hΨf_1, hΨf_supp⟩ := hlift_fix
      have hblp1 : IsBLPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψf)) :=
        isBLPSolution_restrict (by omega : 1 ≤ K) (by omega)
          ((lem_cspiso_implies_aip harK hΨf_w).2.1 hΨf_nn)
      refine ⟨restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψf), hblp1, ?_, ?_⟩
      · change ipOfWidthK harK Ψf (.mu R b a) = 1
        rw [ipOfWidthK_mu_of_hom harK Ψf R b a p hp]
        exact hΨf_1
      · rw [clapZeroConstraint_iff]
        intro r' R' b' a' ha'
        change ipOfWidthK harK Ψf (.mu R' b' a') = 0
        by_cases hex : ∃ q : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
            (A := Equiv.Perm (Fin d)) (Finset.univ.image b'.1),
            ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
        · obtain ⟨q, hq⟩ := hex
          rw [ipOfWidthK_mu_of_hom harK Ψf R' b' a' q hq]
          exact hΨf_supp ⟨Finset.univ.image b'.1, _⟩ q (fun hrob ↦ ha' ⟨q, hq, hrob⟩)
        · exact ipOfWidthK_mu_of_not_hom harK Ψf R' b' a' hex
    have hS_le : clapLe S_rob (clapFixedPoint (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
        (Equiv.Perm (Fin d))) := clapLe_clapFixedPoint hS_stable
    have hcard3 : 3 ≤ Fintype.card (V n) := by
      have := (SimpleGraph.isVertexConnected_iff.mp (h2conn n)).1
      rw [ENat.card_eq_coe_fintype_card] at this; exact_mod_cast this
    -- Step 3 of `CLAP'`: every `b ∈ R^L` has a candidate in `S_rob R b ⊆ S* R b`.
    have hne : CLAPNonempty (CosetLang (Equiv.Perm (Fin d)) 2) (Equiv.Perm (Fin d)) ColorSet := by
      rw [clapNonempty_iff]
      intro r R b
      let Xb : Finset ColorSet := Finset.univ.image b.1
      have hXb : Xb.card ≤ K := Finset.card_image_le.trans (by simpa using R.2.2.1.trans hK2)
      let X2 : Finset (G n).edgeSet :=
        @cfiVarSupport (Multiplicative (ZMod 2)) _ 3 (G n).edgeSet strB2 (isoORProjColors 0 Xb)
      have hX2 : X2.card ≤ k_lift (G n).edgeFinset.card :=
        (@card_cfiVarSupport_le (Multiplicative (ZMod 2)) _ 3 (by omega)
          (G n).edgeSet strB2 _).trans
          (Nat.mul_le_mul_left 3 ((card_isoORProjColors_le 0 Xb).trans hXb))
      obtain ⟨f2_fun, hf2_rob⟩ := hN_rob2 n hn_rob2 H lam2 X2 hX2
      let f2 := partialHomOfRobustlyConsistent H lam2 hcard3 hdeg_n f2_fun hf2_rob
      let p := @isoORLiftPartialHom (CFILang 3) inferInstance inferInstance 2 (by omega)
        ColFam Fam0 Fam1 hfin0 hfin1 d 2 hd2 le_rfl harCFI hszFam hdC0 0 Xb
        (@cfiLiftPartialHom (Multiplicative (ZMod 2)) _ _ 3 (G n).edgeSet _ strB2 d hd2 hdA2_d
          (isoORProjColors 0 Xb) f2)
      let a : {t : Fin r → Equiv.Perm (Fin d) // RelMap R t} :=
        ⟨fun j ↦ p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩,
          p.map_rel R (fun j ↦ ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩) b.2⟩
      exact ⟨a, (clapLe_iff.mp hS_le) R b ⟨p, fun _ ↦ rfl,
        Or.inl ⟨f2, by simpa [f2] using hf2_rob, rfl⟩⟩⟩
  -- Step 4' of `CLAP'`: `Ψ_avg` and `ΞK` restricted to width `1` satisfy `CLAPZeroConstraint S*`.
    have hzero_avg : CLAPZeroConstraint (clapFixedPoint (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
        (Equiv.Perm (Fin d))) (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg)) := by
      rw [clapZeroConstraint_iff]
      intro r' R' b' a' ha'
      change ipOfWidthK harK Ψ_avg (.mu R' b' a') = 0
      by_cases hex : ∃ q : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
          (A := Equiv.Perm (Fin d)) (Finset.univ.image b'.1),
          ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
      · obtain ⟨q, hq⟩ := hex
        rw [ipOfWidthK_mu_of_hom harK Ψ_avg R' b' a' q hq]
        have hnot : ¬ IsLiftRob ⟨Finset.univ.image b'.1, _⟩ q :=
          fun hrob ↦ ha' ((clapLe_iff.mp hS_le) R' b' ⟨q, hq, hrob⟩)
        dsimp only [Ψ_avg]
        rw [hΨ2_supp _ _ hnot, hΨ3_supp _ _ hnot]; ring
      · exact ipOfWidthK_mu_of_not_hom harK Ψ_avg R' b' a' hex
    have hzero_Ξ : CLAPZeroConstraint (clapFixedPoint (CosetLang (Equiv.Perm (Fin d)) 2) ColorSet
        (Equiv.Perm (Fin d))) (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK)) := by
      rw [clapZeroConstraint_iff]
      intro r' R' b' a' ha'
      change ipOfWidthK harK ΞK (.mu R' b' a') = 0
      by_cases hex : ∃ q : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := ColorSet)
          (A := Equiv.Perm (Fin d)) (Finset.univ.image b'.1),
          ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
      · obtain ⟨q, hq⟩ := hex
        rw [ipOfWidthK_mu_of_hom harK ΞK R' b' a' q hq]
        exact hΞK_supp ⟨Finset.univ.image b'.1, _⟩ q
          (fun hrob ↦ ha' ((clapLe_iff.mp hS_le) R' b' ⟨q, hq, hrob⟩))
      · exact ipOfWidthK_mu_of_not_hom harK ΞK R' b' a' hex
    have hBLP1 : IsBLPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg)) :=
      isBLPSolution_restrict (by omega : 1 ≤ K) (by omega) hBLP_K
    have hAIP1 : IsAIPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK)) :=
      isAIPSolution_restrict (by omega : 1 ≤ K) (by omega) hAIP_K
    obtain ⟨Φ_rip, hΦ_rip⟩ := (exists_relativeInteriorPoint_iff
      (extra := CLAPZeroConstraint (clapFixedPoint _ ColorSet _))
      (fun s w _ _ Ψ hΨ ↦ CLAPZeroConstraint.convex_sum _ s w Ψ (fun i hi ↦ (hΨ i hi).2))).mpr
      ⟨_, hBLP1, hzero_avg⟩
    rw [clapPrimeAccepts_iff, bakAcceptsWith_iff]
    refine ⟨hne, Φ_rip, hΦ_rip, restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK), hAIP1,
      hzero_Ξ, fun x hx ↦ ?_⟩
    have h0 : restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg) x = 0 := by
      by_contra hne0
      exact (((isRelativeInteriorPoint_iff.mp hΦ_rip).2.2 x).mp ⟨_, hBLP1, hzero_avg, hne0⟩) hx
    cases x with
    | lam X f => exact hsupp_IP_K (.lam ⟨X.1, X.2.trans (by omega : 1 ≤ K)⟩ f) h0
    | mu R b a => exact hsupp_IP_K (.mu R b a) h0

/-- **Theorem 1.2 (`thm:mainPowerOnGroupCSPs`)**: Classification of the power of `ℤ`-affine
`k`-consistency, `BLP+AIP`, `BA^k`, and `CLAP` on finite group coset-CSPs:
1. Every finite Abelian group coset-CSP is solved by all four algorithms (with `k ≥ max 1 r` for
   `ℤ`-affine `k`-consistency and `k ≥ 1` for `BA^k`).
2. Over `Sym_18^[2]`, none of the four algorithms solves `CSP(Sym_18^[2])` (for any sublinear
   `k ∈ o(n)`).
3. Every odd-order `2`-nilpotent group coset-CSP is solved by all four algorithms, and there exist
   non-Abelian odd-order `2`-nilpotent groups (witnessed explicitly by `SemidirectZ9Z3 ≅ ℤ₉ ⋊ ℤ₃`
   of order `27`). -/
theorem thm_mainPowerOnGroupCSPs :
    -- (1) Abelian groups are solved by all four algorithms
    (∀ (Γ : Type) [CommGroup Γ] [Fintype Γ] (r : ℕ),
      let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      BLPAIPSolves (CosetLang Γ r) Γ ∧
      (∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) → BAkSolves (CosetLang Γ r) Γ k) ∧
      CLAPSolves (CosetLang Γ r) Γ ∧
      (∀ k : ℕ → ℕ, (∀ n, max 1 r ≤ k n) → ZAffineSolves (CosetLang Γ r) Γ k)) ∧
    -- (2) `Sym_18^[2]` is not solved by any of the four algorithms (even for sublinear
    -- `k ∈ o(n)`)
    (∀ (k : ℕ → ℕ), IsSublinear k →
      let _ : (CosetLang (Equiv.Perm (Fin 18)) 2).Structure (Equiv.Perm (Fin 18)) :=
        cosetTemplate (Equiv.Perm (Fin 18)) 2
      ¬ ZAffineSolves (CosetLang (Equiv.Perm (Fin 18)) 2) (Equiv.Perm (Fin 18)) k ∧
      ¬ BLPAIPSolves (CosetLang (Equiv.Perm (Fin 18)) 2) (Equiv.Perm (Fin 18)) ∧
      ¬ BAkSolves (CosetLang (Equiv.Perm (Fin 18)) 2) (Equiv.Perm (Fin 18)) k ∧
      ¬ CLAPSolves (CosetLang (Equiv.Perm (Fin 18)) 2) (Equiv.Perm (Fin 18))) ∧
    -- (3) Odd-order `2`-nilpotent groups are solved by all four algorithms, with a
    -- non-Abelian witness
    ((∀ (Γ : Type) [Group Γ] [Fintype Γ] (r : ℕ),
      Odd (Fintype.card Γ) → IsTwoNilpotent Γ →
      let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      BLPAIPSolves (CosetLang Γ r) Γ ∧
      (∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) → BAkSolves (CosetLang Γ r) Γ k) ∧
      CLAPSolves (CosetLang Γ r) Γ ∧
      (∀ k : ℕ → ℕ, (∀ n, max 1 r ≤ k n) → ZAffineSolves (CosetLang Γ r) Γ k)) ∧
     ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ),
       Odd (Fintype.card Γ) ∧ IsTwoNilpotent Γ ∧ ∃ x y : Γ, x * y ≠ y * x) := by
  have hfinCoset : ∀ (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ),
      Finite (Σ k, (CosetLang Γ r).Relations k) := fun Γ _ _ r ↦ by
    classical
    let f : (Σ k, (CosetLang Γ r).Relations k) → (Σ k : Fin (r + 1), Set (Fin k.1 → Γ)) :=
      fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
    exact Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ by
      have hk : k₁ = k₂ := congrArg (fun s ↦ s.1.1) h
      subst hk
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ _ _ r
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    have _ : Finite (Σ k, (CosetLang Γ r).Relations k) := hfinCoset Γ r
    exact algorithms_solve_of_aipSolves Γ r (fun ⟨R⟩ ↦ R.2.2.1) (thm_abelianSolvedByAIP Γ r)
  · intro k hk
    exact thm_counterexampleSymmetricGroup 18 le_rfl k hk
  · intro Γ _ _ r hodd h2
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    have _ : Finite (Σ k, (CosetLang Γ r).Relations k) := hfinCoset Γ r
    exact algorithms_solve_of_aipSolves Γ r (fun ⟨R⟩ ↦ R.2.2.1)
      (thm_AIPsolvesOdd2nilpotent Γ h2 hodd r)
  · refine ⟨SemidirectZ9Z3, inferInstance, inferInstance, ?_⟩
    obtain ⟨_, hodd, h2, hnonab⟩ := semidirectZ9Z3_witness
    exact ⟨hodd, h2, hnonab⟩

end Papers.arxiv_2407_09097
