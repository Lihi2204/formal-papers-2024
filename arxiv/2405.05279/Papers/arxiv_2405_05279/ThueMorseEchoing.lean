module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair
public import Papers.arxiv_2405_05279.Echoing

/-!
# Non-Echoing Property of the Binary Thue–Morse Fixed Point

Proof under standard Lean axioms that the prolongable fixed point
`prolongFixedPoint thueMorseSubstitution 0` of the primitive binary Thue–Morse substitution is
neither eventually periodic nor echoing, even though `trivialCoincidenceFinset` is nonempty and
satisfies `SatisfiesCoincidenceCondition`. This establishes that return-pair anchoring
(`TerminatesWithCoincidence`) is indispensable in the balanced-pair echoing criterion.

## Main declarations

* `not_isEventuallyPeriodicOneSided_thueMorseFixedPoint`:
  `prolongFixedPoint thueMorseSubstitution 0` is not eventually periodic.
* `not_isEchoing_thueMorseFixedPoint`: `prolongFixedPoint thueMorseSubstitution 0` is not echoing
  (every shift pair `r < s` produces mismatch density strictly above `1 / 8` on arbitrarily long
  prefixes).
* `exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing`: witness
  showing that `SatisfiesCoincidenceCondition φ Γ` without return-pair anchoring does not imply
  eventual periodicity or echoing for a fixed point of a primitive substitution.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{lem:binary}` (lines 797–812):
  `not_isEventuallyPeriodicOneSided_thueMorseFixedPoint`,
  `not_isEchoing_thueMorseFixedPoint`,
  `exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing`.

## Formalization Notes

* Statement discrepancy (`\label{lem:binary}`, `CobhamPisotarXiv.tex:797-805` vs `811-812`): the
  stated hypothesis asks only for a finite set `Γ` of balanced pairs satisfying
  `SatisfiesCoincidenceCondition φ Γ`, omitting the anchoring condition that `Γ` covers the return
  balanced pairs of a nonempty prefix of `u` (`TerminatesWithCoincidence φ u x`), which the proof
  uses at lines 811–812. Without return-pair anchoring, `trivialCoincidenceFinset φ` satisfies the
  coincidence condition for every `φ`, and
  `exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing` shows that
  `prolongFixedPoint thueMorseSubstitution 0` is neither eventually periodic nor echoing.
-/

public section

open Finset InfiniteWord SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

section ThueMorseCounterexample

private lemma isProlongableAt_thueMorseSubstitution :
    IsProlongableAt thueMorseSubstitution 0 :=
  ⟨fun a ↦ by fin_cases a <;> decide, rfl, by decide⟩

private lemma length_thueMorseSubstitution (a : Fin 2) :
    (thueMorseSubstitution a).length = 2 := by fin_cases a <;> rfl

private lemma thueMorseFixedPoint_two_mul (m : ℕ) :
    prolongFixedPoint thueMorseSubstitution 0 (2 * m) =
      prolongFixedPoint thueMorseSubstitution 0 m ∧
    prolongFixedPoint thueMorseSubstitution 0 (2 * m + 1) =
      prolongFixedPoint thueMorseSubstitution 0 m + 1 := by
  have hfp := isFixedPoint_prolongFixedPoint isProlongableAt_thueMorseSubstitution m
  have hbs : blockStart thueMorseSubstitution (prolongFixedPoint thueMorseSubstitution 0) m =
      2 * m := by
    rw [blockStart_def]
    simp [length_thueMorseSubstitution, mul_comm]
  rw [hbs, length_thueMorseSubstitution] at hfp
  have h0 := congrArg (·[0]?) hfp
  have h1 := congrArg (·[1]?) hfp
  rw [List.getElem?_eq_getElem (by simp), getElem_infSlice, add_zero] at h0
  rw [List.getElem?_eq_getElem (by simp), getElem_infSlice] at h1
  generalize prolongFixedPoint thueMorseSubstitution 0 m = a at h0 h1
  fin_cases a <;> simp_all

private lemma thueMorseFixedPoint_pow_two_mul_add :
    ∀ (v k t : ℕ), t < 2 ^ v →
      prolongFixedPoint thueMorseSubstitution 0 (2 ^ v * k + t) =
        prolongFixedPoint thueMorseSubstitution 0 k +
          prolongFixedPoint thueMorseSubstitution 0 t := by
  intro v; induction v with
  | zero =>
    intro k t ht
    obtain rfl : t = 0 := by omega
    simp [prolongFixedPoint_zero]
  | succ v ih =>
    intro k t ht
    have hq_lt : t / 2 < 2 ^ v := by rw [pow_succ] at ht; omega
    have hdiv := Nat.div_add_mod t 2
    rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
    · have ht_eq : t = 2 * (t / 2) := by omega
      have harg : 2 ^ (v + 1) * k + t = 2 * (2 ^ v * k + t / 2) := by
        rw [pow_succ]; ring_nf; omega
      have ht_v : prolongFixedPoint thueMorseSubstitution 0 t =
          prolongFixedPoint thueMorseSubstitution 0 (t / 2) := by
        conv_lhs => rw [ht_eq]
        exact (thueMorseFixedPoint_two_mul (t / 2)).1
      rw [harg, (thueMorseFixedPoint_two_mul _).1, ih k (t / 2) hq_lt, ht_v]
    · have ht_eq : t = 2 * (t / 2) + 1 := by omega
      have harg : 2 ^ (v + 1) * k + t = 2 * (2 ^ v * k + t / 2) + 1 := by
        rw [pow_succ]; ring_nf; omega
      have ht_v : prolongFixedPoint thueMorseSubstitution 0 t =
          prolongFixedPoint thueMorseSubstitution 0 (t / 2) + 1 := by
        conv_lhs => rw [ht_eq]
        exact (thueMorseFixedPoint_two_mul (t / 2)).2
      rw [harg, (thueMorseFixedPoint_two_mul _).2, ih k (t / 2) hq_lt, add_assoc, ht_v]

private lemma exists_thueMorse_mismatch_odd_shift (q l : ℕ) :
    prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q) + (2 * q + 1)) ≠
      prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q)) ∨
    prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q) + 1 + (2 * q + 1)) ≠
      prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q) + 1) := by
  by_contra! h; obtain ⟨h1, h2⟩ := h
  rw [show 2 * (2 * l + q) + (2 * q + 1) = 2 * (2 * (l + q)) + 1 by omega,
    (thueMorseFixedPoint_two_mul _).2, (thueMorseFixedPoint_two_mul (l + q)).1,
    (thueMorseFixedPoint_two_mul (2 * l + q)).1] at h1
  rw [show 2 * (2 * l + q) + 1 + (2 * q + 1) = 2 * (2 * (l + q) + 1) by omega,
    (thueMorseFixedPoint_two_mul _).1, (thueMorseFixedPoint_two_mul (l + q)).2,
    (thueMorseFixedPoint_two_mul (2 * l + q)).2] at h2
  generalize prolongFixedPoint thueMorseSubstitution 0 (l + q) = x at h1 h2
  generalize prolongFixedPoint thueMorseSubstitution 0 (2 * l + q) = y at h1 h2
  fin_cases x <;> fin_cases y <;> simp_all

/-- The prolongable fixed point `prolongFixedPoint thueMorseSubstitution 0` of the binary
Thue–Morse substitution is not eventually periodic. -/
theorem not_isEventuallyPeriodicOneSided_thueMorseFixedPoint :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided
        (prolongFixedPoint thueMorseSubstitution 0) := by
  suffices hno : ∀ p : ℕ, 0 < p →
      (∃ N : ℕ, ∀ i ≥ N, prolongFixedPoint thueMorseSubstitution 0 (i + p) =
        prolongFixedPoint thueMorseSubstitution 0 i) → False from
    fun ⟨p, hp, hN⟩ ↦ hno p hp hN
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp ⟨N, hN⟩
    rcases Nat.mod_two_eq_zero_or_one p with heven | hodd
    · refine ih (p / 2) (by omega) (by omega) ⟨N, fun i hi ↦ ?_⟩
      rw [← (thueMorseFixedPoint_two_mul (i + p / 2)).1,
        show 2 * (i + p / 2) = 2 * i + p by omega,
        hN (2 * i) (by omega), (thueMorseFixedPoint_two_mul i).1]
    · have hp_eq : p = 2 * (p / 2) + 1 := by omega
      rcases exists_thueMorse_mismatch_odd_shift (p / 2) N with h1 | h2
      · exact h1 (hp_eq ▸ hN (2 * (2 * N + p / 2)) (by omega))
      · exact h2 (hp_eq ▸ hN (2 * (2 * N + p / 2) + 1) (by omega))

private lemma exists_pow_two_mul_odd :
    ∀ d : ℕ, 0 < d → ∃ v q : ℕ, d = 2 ^ v * (2 * q + 1) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd; rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
    · obtain ⟨v, q, hvq⟩ := ih (d / 2) (by omega) (by omega)
      exact ⟨v + 1, q, by calc d = 2 * (d / 2) := by omega
        _ = 2 * (2 ^ v * (2 * q + 1)) := by rw [hvq]
        _ = 2 ^ (v + 1) * (2 * q + 1) := by ring⟩
    · exact ⟨0, d / 2, by simp; omega⟩

private lemma thueMorse_mismatch_card_gt {r s : ℕ} (hrs : r < s) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      M < 8 * ((Finset.range (M + 1)).filter fun i ↦
        prolongFixedPoint thueMorseSubstitution 0 (i + s) ≠
          prolongFixedPoint thueMorseSubstitution 0 (i + r)).card := by
  obtain ⟨v, q, hd_eq⟩ := exists_pow_two_mul_odd (s - r) (by omega)
  let B : ℕ := 2 ^ v
  have hB_eq : B = 2 ^ v := rfl
  have hB_pos : 1 ≤ B := Nat.one_le_pow v 2 (by omega)
  have hs_eq : s = r + B * (2 * q + 1) := by dsimp only [B]; omega
  have hB_le_s : B ≤ s := by
    have : B ≤ B * (2 * q + 1) := Nat.le_mul_of_pos_right B (by omega)
    omega
  let kBad : ℕ → ℕ := fun l ↦
    if prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q) + (2 * q + 1)) ≠
        prolongFixedPoint thueMorseSubstitution 0 (2 * (2 * l + q)) then
      2 * (2 * l + q) else 2 * (2 * l + q) + 1
  have hkBad_ne : ∀ l : ℕ,
      prolongFixedPoint thueMorseSubstitution 0 (kBad l + (2 * q + 1)) ≠
        prolongFixedPoint thueMorseSubstitution 0 (kBad l) := fun l ↦ by
    dsimp only [kBad]; split_ifs with h
    · exact h
    · exact (exists_thueMorse_mismatch_odd_shift q l).resolve_left h
  have hkBad_bd : ∀ l : ℕ, 4 * l + 2 * q ≤ kBad l ∧ kBad l ≤ 4 * l + 2 * q + 1 := fun l ↦ by
    dsimp only [kBad]; split_ifs <;> omega
  refine ⟨16 * B * (r + 1) + 8 * s + 1, fun M hM ↦ ?_⟩
  let L_hi : ℕ := (M - 2 * s) / (4 * B)
  let P : Finset (ℕ × ℕ) := Finset.Icc r L_hi ×ˢ Finset.range B
  let f : ℕ × ℕ → ℕ := fun p ↦ B * kBad p.1 + p.2 - r
  have hf_mem : ∀ p ∈ P, f p ∈ (Finset.range (M + 1)).filter fun i ↦
      prolongFixedPoint thueMorseSubstitution 0 (i + s) ≠
        prolongFixedPoint thueMorseSubstitution 0 (i + r) := fun ⟨l, t⟩ hp ↦ by
    have hl := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have ht := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hkb := hkBad_bd l
    have hr_le : r ≤ B * kBad l + t := by have := Nat.le_mul_of_pos_left (kBad l) hB_pos; omega
    have hf_r : f (l, t) + r = B * kBad l + t := Nat.sub_add_cancel hr_le
    have hf_s : f (l, t) + s = B * (kBad l + (2 * q + 1)) + t := by
      rw [hs_eq, ← Nat.add_assoc, hf_r]; ring
    have hmis : prolongFixedPoint thueMorseSubstitution 0 (f (l, t) + s) ≠
        prolongFixedPoint thueMorseSubstitution 0 (f (l, t) + r) := by
      rw [hf_s, hf_r, hB_eq,
        thueMorseFixedPoint_pow_two_mul_add v (kBad l + (2 * q + 1)) t (hB_eq ▸ ht),
        thueMorseFixedPoint_pow_two_mul_add v (kBad l) t (hB_eq ▸ ht)]
      intro heq; apply hkBad_ne l
      generalize prolongFixedPoint thueMorseSubstitution 0 (kBad l + (2 * q + 1)) = a at heq ⊢
      generalize prolongFixedPoint thueMorseSubstitution 0 (kBad l) = b at heq ⊢
      generalize prolongFixedPoint thueMorseSubstitution 0 t = c at heq
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    have hmul_le : 4 * B * l ≤ M - 2 * s := by
      calc 4 * B * l ≤ 4 * B * L_hi := Nat.mul_le_mul_left (4 * B) hl.2
        _ = L_hi * (4 * B) := Nat.mul_comm _ _
        _ ≤ M - 2 * s := Nat.div_mul_le_self _ _
    have hprod : B * kBad l ≤ 4 * B * l + B * (2 * q + 1) := by
      calc B * kBad l ≤ B * (4 * l + 2 * q + 1) := Nat.mul_le_mul_left B hkb.2
        _ = 4 * B * l + B * (2 * q + 1) := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmis⟩
  have hf_inj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    rintro ⟨l₁, t₁⟩ hp₁ ⟨l₂, t₂⟩ hp₂ heq
    have hl₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).1).1
    have hl₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).1).1
    have ht₁ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have ht₂ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hkb₁ := hkBad_bd l₁; have hkb₂ := hkBad_bd l₂
    have hr₁ : r ≤ B * kBad l₁ + t₁ := by have := Nat.le_mul_of_pos_left (kBad l₁) hB_pos; omega
    have hr₂ : r ≤ B * kBad l₂ + t₂ := by have := Nat.le_mul_of_pos_left (kBad l₂) hB_pos; omega
    have hsum : B * kBad l₁ + t₁ = B * kBad l₂ + t₂ := by
      have : B * kBad l₁ + t₁ - r = B * kBad l₂ + t₂ - r := heq; omega
    have hk_eq : kBad l₁ = kBad l₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : B * kBad l₁ + B ≤ B * kBad l₂ := by
          simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left B hlt
        omega
      · have : B * kBad l₂ + B ≤ B * kBad l₁ := by
          simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left B hgt
        omega
    exact Prod.ext (by omega) (by rw [hk_eq] at hsum; omega)
  have hcard_le := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hBr8 : 8 * (B * r) ≤ 16 * B * (r + 1) := by
    calc 8 * (B * r) ≤ 8 * (B * (r + 1)) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left B (Nat.le_succ r))
      _ ≤ 16 * (B * (r + 1)) := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * B * (r + 1) := (Nat.mul_assoc 16 B (r + 1)).symm
  have hL_ge : r ≤ L_hi := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * B)).mpr
    (by rw [show r * (4 * B) = 4 * (B * r) by ring]; omega)
  have hP_card : P.card = (L_hi + 1 - r) * B := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
  have hdiv_gt : M - 2 * s < 4 * B * (L_hi + 1) := by
    have h1 : 4 * B * L_hi + (M - 2 * s) % (4 * B) = M - 2 * s := Nat.div_add_mod _ _
    have h2 : (M - 2 * s) % (4 * B) < 4 * B := Nat.mod_lt _ (by omega)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hmul4 : 4 * B * (L_hi + 1) ≤
      4 * ((Finset.range (M + 1)).filter fun i ↦
        prolongFixedPoint thueMorseSubstitution 0 (i + s) ≠
          prolongFixedPoint thueMorseSubstitution 0 (i + r)).card + 4 * (B * r) := by
    have hlin : 4 * B * (L_hi + 1) = 4 * ((L_hi + 1 - r) * B) + 4 * (B * r) := by
      calc 4 * B * (L_hi + 1) = 4 * B * ((L_hi + 1 - r) + r) := by
            rw [Nat.sub_add_cancel (by omega : r ≤ L_hi + 1)]
        _ = 4 * ((L_hi + 1 - r) * B) + 4 * (B * r) := by ring
    rw [hlin]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hP_card ▸ hcard_le)) _
  omega

/-- The prolongable fixed point `prolongFixedPoint thueMorseSubstitution 0` of the binary
Thue–Morse substitution is not echoing. -/
theorem not_isEchoing_thueMorseFixedPoint :
    ¬ IsEchoing (prolongFixedPoint thueMorseSubstitution 0) := by
  intro hu
  obtain ⟨r, s, I, hrs, _, hInt, hLt, hcov, ⟨δ₀, hδ₀, n₀, hden⟩, _, _, _⟩ :=
    isEchoing_iff.mp hu (1 / 16) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := thueMorse_mismatch_card_gt (hrs n₀)
  let δ : ℕ := max δ₀ (max M₀ 1)
  have hδ_ge : δ₀ ≤ δ := le_max_left _ _
  have hδ1 : 1 ≤ δ := hδ₀.trans hδ_ge
  let S : Finset ℕ := (Finset.Icc 1 δ).biUnion (I n₀)
  have hneS : S.Nonempty := biUnion_Icc_one_nonempty (fun j ↦ (hInt n₀ j).nonempty) hδ1
  let T : ℕ := S.max' hneS
  have hT_eq : T = (I n₀ δ).max' (hInt n₀ δ).nonempty :=
    max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt n₀ j).nonempty) (hLt n₀) hδ1 hneS
  have hδ_le_T : δ ≤ T := hT_eq ▸ le_of_mem_natIntervalLt_chain
    (fun j ↦ (hInt n₀ j).nonempty) (hLt n₀) ((I n₀ δ).max'_mem (hInt n₀ δ).nonempty)
  have hsub : ((Finset.range (T + 1)).filter fun i ↦
      prolongFixedPoint thueMorseSubstitution 0 (i + s n₀) ≠
        prolongFixedPoint thueMorseSubstitution 0 (i + r n₀)) ⊆ S := fun i hi ↦ by
    obtain ⟨hiT, hmis⟩ := Finset.mem_filter.mp hi
    have hi_le : i ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiT)
    obtain ⟨j, hj1, hij⟩ := hcov n₀ i hmis
    have hjδ : j ≤ δ := by
      by_contra hgt
      have := NatIntervalLt.of_chain_lt (fun k ↦ (hInt n₀ k).nonempty) (hLt n₀)
        (by omega : δ < j) T (hT_eq ▸ (I n₀ δ).max'_mem (hInt n₀ δ).nonempty) i hij
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjδ⟩, hij⟩
  have hT_lt : T < 8 * S.card :=
    (hM₀ T ((le_max_left M₀ 1).trans ((le_max_right δ₀ _).trans hδ_le_T))).trans_le
      (Nat.mul_le_mul_left 8 (Finset.card_le_card hsub))
  have hden_le := hden δ hδ_ge n₀ le_rfl hneS
  rw [finsetDensity_def] at hden_le
  have h16 : (16 : ℝ) * (S.card : ℝ) ≤ (T : ℝ) := by
    have := (div_le_iff₀ (by exact_mod_cast (by omega : 0 < T) : (0 : ℝ) < (T : ℝ))).mp hden_le
    linarith
  have : 16 * S.card ≤ T := by exact_mod_cast h16
  omega

/-- **Counterexample to the un-anchored coincidence formulation**: there exist a primitive binary
substitution `φ`, a fixed point `u` of `φ`, and a nonempty finite set `Γ` of irreducible balanced
pairs satisfying `SatisfiesCoincidenceCondition φ Γ` such that `u` is neither eventually periodic
nor echoing. -/
theorem exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing :
    ∃ (φ : Fin 2 → List (Fin 2)) (u : ℕ → Fin 2) (Γ : Finset (List (Fin 2) × List (Fin 2))),
      IsPrimitive φ ∧ IsFixedPoint φ u ∧ Γ.Nonempty ∧ SatisfiesCoincidenceCondition φ Γ ∧
        ¬ InfiniteWord.IsEventuallyPeriodicOneSided u ∧ ¬ IsEchoing u :=
  ⟨thueMorseSubstitution, prolongFixedPoint thueMorseSubstitution 0,
    trivialCoincidenceFinset thueMorseSubstitution,
    isPrimitive_thueMorseSubstitution,
    isFixedPoint_prolongFixedPoint isProlongableAt_thueMorseSubstitution,
    ⟨([0], [0]), mem_trivialCoincidenceFinset_iff.mpr ⟨0, 0, by decide, rfl⟩⟩,
    satisfiesCoincidenceCondition_trivialCoincidenceFinset thueMorseSubstitution,
    not_isEventuallyPeriodicOneSided_thueMorseFixedPoint,
    not_isEchoing_thueMorseFixedPoint⟩

end ThueMorseCounterexample

end Papers.arxiv_2405_05279
