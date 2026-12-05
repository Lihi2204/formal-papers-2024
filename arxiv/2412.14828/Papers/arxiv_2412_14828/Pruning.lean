module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.PruningEquiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Pruning Space-Size Analysis (`main.tex:161-164, 1121-1279`)

Proves the equivalence-closure cardinality classification (`{3, 6, 12}` for `N ≥ 1`), the exact
Burnside formula for `prunedSpaceCard N` (even and odd cases `main.tex:1221, 1272`), the
asymptotic reduction factor `1/12` (`main.tex:1278`), and the Case-1 counterexamples at odd
`N = 1, 3` refuting the literal merged formula in `main.tex:162`.

## Main results

- `pruningClosure_card_mem`: for `N ≥ 1`, every equivalence closure has cardinality `3`, `6`,
  or `12` (`main.tex:1123-1130`).
- `twelve_mul_prunedSpaceCard`: exact natural-number Burnside identity.
- `theorem_3_pruning_space_size_even`, `theorem_3_pruning_space_size_odd`,
  `theorem_3_pruning_space_size`, `theorem_3_pruning_asymptotic`: exact pruned space size and
  asymptotic reduction factor `1/12`.
- `theorem_3_literal_fails_at_one`, `theorem_3_literal_fails_at_three`: Case-1 counterexamples
  refuting the literal merged formula `main.tex:162` at odd `N = 1, 3`.
-/

public section

namespace Papers.arxiv_2412_14828

open scoped Real

/-! ### Closure cardinality classification `{3, 6, 12}` (`main.tex:1123-1130`) -/

private lemma perm_eq_of_rearrangePair_eq_two {σ τ : Equiv.Perm (Fin 3)} {p q : QubitPair3}
    (hpq : p ≠ q) (hp : rearrangePair σ p = rearrangePair τ p)
    (hq : rearrangePair σ q = rearrangePair τ q) : σ = τ := by
  revert σ τ p q hpq hp hq; decide

/-- **Theorem 3, Part 1 (`main.tex:1123-1130`)**: For every `N ≥ 1`, every equivalence closure
`pruningClosure S` under qubit rearrangement and circuit reversion has size `3`, `6`, or `12`. -/
theorem pruningClosure_card_mem {N : ℕ} (hN : 1 ≤ N) (S : CircuitStructure N) :
    (pruningClosure S).card ∈ ({3, 6, 12} : Set ℕ) := by
  classical
  have hmem_iff (S' : CircuitStructure N) :
      S' ∈ pruningClosure S ↔ ∃ g : PruningGroup, g • S = S' := by
    rw [mem_pruningClosure_iff, pruningEquiv_iff_orbit]
  have hconst_or : (∃ p : QubitPair3, ∀ i, S i = p) ∨ (∃ i j, S i ≠ S j) := by
    by_cases h : ∀ i j, S i = S j
    · exact Or.inl ⟨S ⟨0, by omega⟩, fun i => h i ⟨0, by omega⟩⟩
    · push Not at h; exact Or.inr h
  rcases hconst_or with ⟨p, hp⟩ | ⟨i0, j0, hij⟩
  · left
    have hset : pruningClosure S = {fun _ => QubitPair3.p01, fun _ => QubitPair3.p02,
        fun _ => QubitPair3.p12} := by
      ext S'
      rw [hmem_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨σ, a⟩, rfl⟩
        have hval : ∀ i, (((σ, a) : PruningGroup) • S) i = rearrangePair σ p := by
          intro i
          rcases z2_eq_one_or_rev a with rfl | rfl
          · rw [smul_one_right, rearrangeStructure_apply, hp]
          · rw [smul_rev_right, rearrangeStructure_apply, reverseStructure_apply, hp]
        cases hq : rearrangePair σ p
        · left; funext i; rw [hval i, hq]
        · right; left; funext i; rw [hval i, hq]
        · right; right; funext i; rw [hval i, hq]
      · intro hq
        have hex : ∀ p0 q0 : QubitPair3, ∃ σ : Equiv.Perm (Fin 3), rearrangePair σ p0 = q0 := by
          decide
        rcases hq with rfl | rfl | rfl
        · obtain ⟨σ, hσ⟩ := hex p .p01
          refine ⟨(σ, 1), ?_⟩
          rw [smul_one_right]; funext i; rw [rearrangeStructure_apply, hp, hσ]
        · obtain ⟨σ, hσ⟩ := hex p .p02
          refine ⟨(σ, 1), ?_⟩
          rw [smul_one_right]; funext i; rw [rearrangeStructure_apply, hp, hσ]
        · obtain ⟨σ, hσ⟩ := hex p .p12
          refine ⟨(σ, 1), ?_⟩
          rw [smul_one_right]; funext i; rw [rearrangeStructure_apply, hp, hσ]
    rw [hset]
    have h12 : (fun _ : Fin N => QubitPair3.p01) ≠ (fun _ => QubitPair3.p02) := by
      intro h; exact QubitPair3.noConfusion (congrFun h ⟨0, by omega⟩)
    have h13 : (fun _ : Fin N => QubitPair3.p01) ≠ (fun _ => QubitPair3.p12) := by
      intro h; exact QubitPair3.noConfusion (congrFun h ⟨0, by omega⟩)
    have h23 : (fun _ : Fin N => QubitPair3.p02) ≠ (fun _ => QubitPair3.p12) := by
      intro h; exact QubitPair3.noConfusion (congrFun h ⟨0, by omega⟩)
    simp [h12, h13, h23]
  · let A : Finset (CircuitStructure N) :=
      Finset.univ.image (fun σ : Equiv.Perm (Fin 3) => rearrangeStructure σ S)
    let B : Finset (CircuitStructure N) :=
      Finset.univ.image (fun σ : Equiv.Perm (Fin 3) => rearrangeStructure σ (reverseStructure S))
    have hA_inj : Function.Injective (fun σ : Equiv.Perm (Fin 3) => rearrangeStructure σ S) := by
      intro σ τ h
      exact perm_eq_of_rearrangePair_eq_two hij
        (by simpa [rearrangeStructure_apply] using congrFun h i0)
        (by simpa [rearrangeStructure_apply] using congrFun h j0)
    have hB_inj : Function.Injective
        (fun σ : Equiv.Perm (Fin 3) => rearrangeStructure σ (reverseStructure S)) := by
      intro σ τ h
      have hne : reverseStructure S (Fin.rev i0) ≠ reverseStructure S (Fin.rev j0) := by
        simpa [reverseStructure_apply, Fin.rev_rev] using hij
      exact perm_eq_of_rearrangePair_eq_two hne
        (by simpa [rearrangeStructure_apply] using congrFun h (Fin.rev i0))
        (by simpa [rearrangeStructure_apply] using congrFun h (Fin.rev j0))
    have hA_card : A.card = 6 := by
      rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]; rfl
    have hB_card : B.card = 6 := by
      rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]; rfl
    have hunion : pruningClosure S = A ∪ B := by
      ext S'
      rw [hmem_iff, Finset.mem_union]
      simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨σ, a⟩, rfl⟩
        rcases z2_eq_one_or_rev a with rfl | rfl
        · exact Or.inl ⟨σ, (smul_one_right σ S).symm⟩
        · exact Or.inr ⟨σ, (smul_rev_right σ S).symm⟩
      · rintro (⟨σ, rfl⟩ | ⟨σ, rfl⟩)
        · exact ⟨(σ, 1), smul_one_right σ S⟩
        · exact ⟨(σ, z2Rev), smul_rev_right σ S⟩
    rw [hunion]
    by_cases hrev : ∃ σ : Equiv.Perm (Fin 3), rearrangeStructure σ S = reverseStructure S
    · right; left
      rcases hrev with ⟨σ0, hσ0⟩
      have hAB : B = A := by
        ext S'
        simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨τ, rfl⟩
          refine ⟨τ * σ0, ?_⟩
          funext i; simp [rearrangeStructure_apply, ← hσ0, rearrangePair_mul]
        · rintro ⟨τ, rfl⟩
          refine ⟨τ * σ0⁻¹, ?_⟩
          funext i
          have h := congrFun hσ0 i
          simp only [rearrangeStructure_apply] at h ⊢
          rw [← h, ← rearrangePair_mul, inv_mul_cancel_right]
      rw [hAB, Finset.union_idempotent, hA_card]
    · right; right
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro S' hS'A hS'B
        simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hS'A hS'B
        rcases hS'A with ⟨σ, rfl⟩
        rcases hS'B with ⟨τ, hτ⟩
        apply hrev
        refine ⟨τ⁻¹ * σ, ?_⟩
        funext i
        have hi := congrFun hτ i
        simp only [rearrangeStructure_apply] at hi ⊢
        rw [rearrangePair_mul, ← hi, ← rearrangePair_mul, inv_mul_cancel, rearrangePair_one]
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
      norm_num

/-! ### Fixed-point counts and Theorem 3 (`main.tex:1131-1278`) -/

private lemma card_fixedBy_rearrange {N : ℕ} (σ : Equiv.Perm (Fin 3)) :
    Fintype.card {S : CircuitStructure N // rearrangeStructure σ S = S} =
      (Fintype.card {p : QubitPair3 // rearrangePair σ p = p}) ^ N := by
  let e : {S : CircuitStructure N // rearrangeStructure σ S = S} ≃
      (Fin N → {p : QubitPair3 // rearrangePair σ p = p}) :=
    { toFun := fun ⟨S, hS⟩ i => ⟨S i, by simpa [rearrangeStructure_apply] using congrFun hS i⟩
      invFun := fun f => ⟨fun i => (f i).1, funext fun i => by
        rw [rearrangeStructure_apply]; exact (f i).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma card_fixedBy_rev_id (N : ℕ) :
    Fintype.card {S : CircuitStructure N // reverseStructure S = S} = 3 ^ ((N + 1) / 2) := by
  let e : {S : CircuitStructure N // reverseStructure S = S} ≃
      (Fin ((N + 1) / 2) → QubitPair3) :=
    { toFun := fun ⟨S, _⟩ i => S ⟨i.val, by omega⟩
      invFun := fun f =>
        ⟨fun j => if h : j.val < (N + 1) / 2 then f ⟨j.val, h⟩
          else f ⟨N - 1 - j.val, by omega⟩, by
          funext j
          rw [reverseStructure_apply]
          dsimp only [Fin.rev]
          by_cases h1 : j.val < (N + 1) / 2
          · by_cases h2 : N - (j.val + 1) < (N + 1) / 2
            · have heq : N - (j.val + 1) = j.val := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · simp only [h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
          · have h2 : N - (j.val + 1) < (N + 1) / 2 := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)⟩
      left_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext; funext j
        by_cases h1 : j.val < (N + 1) / 2
        · simp [h1]
        · simp only [h1, ↓reduceDIte]
          have h := congrFun hS j
          rw [reverseStructure_apply] at h
          dsimp only [Fin.rev] at h
          rw [← h]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun f => by
        funext i; simp [i.isLt] }
  rw [Fintype.card_congr e, Fintype.card_fun, card_qubitPair3, Fintype.card_fin]

private lemma card_fixedBy_rev_invol {N : ℕ} (σ : Equiv.Perm (Fin 3))
    (hsq : σ * σ = 1) (hfix1 : Fintype.card {p : QubitPair3 // rearrangePair σ p = p} = 1) :
    Fintype.card {S : CircuitStructure N // rearrangeStructure σ (reverseStructure S) = S} =
      3 ^ (N / 2) := by
  have hinv : ∀ p, rearrangePair σ (rearrangePair σ p) = p := by
    intro p; rw [← rearrangePair_mul, hsq, rearrangePair_one]
  obtain ⟨p0, hp0⟩ : ∃ p0 : QubitPair3, rearrangePair σ p0 = p0 := by
    have hpos : 0 < Fintype.card {p : QubitPair3 // rearrangePair σ p = p} := by omega
    obtain ⟨⟨p0, hp0⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨p0, hp0⟩
  have hp0_uniq : ∀ p, rearrangePair σ p = p → p = p0 := by
    intro p hp
    have hsub : Subsingleton {q : QubitPair3 // rearrangePair σ q = q} :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨p, hp⟩ : {q : QubitPair3 // rearrangePair σ q = q}) ⟨p0, hp0⟩)
  let e : {S : CircuitStructure N // rearrangeStructure σ (reverseStructure S) = S} ≃
      (Fin (N / 2) → QubitPair3) :=
    { toFun := fun ⟨S, _⟩ i => S ⟨i.val, by omega⟩
      invFun := fun f =>
        ⟨fun j =>
          if h1 : j.val < N / 2 then f ⟨j.val, h1⟩
          else if h2 : N - 1 - j.val < N / 2 then rearrangePair σ (f ⟨N - 1 - j.val, h2⟩)
          else p0, by
          funext j
          rw [rearrangeStructure_apply, reverseStructure_apply]
          dsimp only [Fin.rev]
          by_cases h1 : j.val < N / 2
          · have hrev1 : ¬(N - (j.val + 1) < N / 2) := by omega
            have hrev2 : N - 1 - (N - (j.val + 1)) < N / 2 := by omega
            simp only [h1, hrev1, hrev2, ↓reduceDIte, hinv]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · by_cases h2 : N - 1 - j.val < N / 2
            · have hrev1 : N - (j.val + 1) < N / 2 := by omega
              simp only [h1, h2, hrev1, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp only; omega)
            · have hrev1 : ¬(N - (j.val + 1) < N / 2) := by omega
              have hrev2 : ¬(N - 1 - (N - (j.val + 1)) < N / 2) := by omega
              simp only [h1, h2, hrev1, hrev2, ↓reduceDIte, hp0]⟩
      left_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext; funext j
        by_cases h1 : j.val < N / 2
        · simp [h1]
        · by_cases h2 : N - 1 - j.val < N / 2
          · simp only [h1, h2, ↓reduceDIte]
            have h := congrFun hS j
            rw [rearrangeStructure_apply, reverseStructure_apply] at h
            dsimp only [Fin.rev] at h
            rw [← h]; congr 2; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, ↓reduceDIte]
            have hmid : Fin.rev j = j := Fin.ext (by dsimp [Fin.rev]; omega)
            have h := congrFun hS j
            rw [rearrangeStructure_apply, reverseStructure_apply, hmid] at h
            exact (hp0_uniq (S j) h).symm
      right_inv := fun f => by
        funext i; simp [i.isLt] }
  rw [Fintype.card_congr e, Fintype.card_fun, card_qubitPair3, Fintype.card_fin]

private lemma card_fixedBy_rev_order3 {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin 3))
    (hfix0 : ∀ p : QubitPair3, rearrangePair (σ * σ) p ≠ p) :
    Fintype.card {S : CircuitStructure N // rearrangeStructure σ (reverseStructure S) = S} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨S, hS⟩ => ?_⟩
  let i0 : Fin N := ⟨0, by omega⟩
  have h1 := congrFun hS i0
  have h2 := congrFun hS (Fin.rev i0)
  rw [rearrangeStructure_apply, reverseStructure_apply] at h1 h2
  rw [Fin.rev_rev] at h2
  have h3 : rearrangePair (σ * σ) (S i0) = S i0 := by
    rw [rearrangePair_mul, h2, h1]
  exact hfix0 (S i0) h3

/-- Exact natural-number Burnside identity for `12 * prunedSpaceCard N` (`N ≥ 1`). -/
theorem twelve_mul_prunedSpaceCard {N : ℕ} (hN : 1 ≤ N) :
    12 * prunedSpaceCard N = 3 ^ N + 3 ^ ((N + 1) / 2) + 3 * 3 ^ (N / 2) + 3 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := PruningGroup) (X := CircuitStructure N)
  rw [card_pruningGroup, ← prunedSpaceCard_eq N] at hburn
  rw [mul_comm] at hburn
  rw [← hburn, Fintype.sum_prod_type]
  have hsum_z2 (f : Multiplicative (ZMod 2) → ℕ) :
      ∑ a : Multiplicative (ZMod 2), f a = f 1 + f z2Rev := by
    have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, z2Rev} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact z2_eq_one_or_rev a
    rw [hu, Finset.sum_pair one_ne_z2Rev]
  simp_rw [hsum_z2]
  rw [Finset.sum_add_distrib]
  have hfix0 (σ : Equiv.Perm (Fin 3)) :
      Fintype.card (MulAction.fixedBy (CircuitStructure N) ((σ, 1) : PruningGroup)) =
      Fintype.card {S : CircuitStructure N // rearrangeStructure σ S = S} := by
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S, by
          simpa [MulAction.mem_fixedBy, smul_one_right] using hS⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, by
          simpa [MulAction.mem_fixedBy, smul_one_right] using hS⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hfix1 (σ : Equiv.Perm (Fin 3)) :
      Fintype.card (MulAction.fixedBy (CircuitStructure N) ((σ, z2Rev) : PruningGroup)) =
      Fintype.card {S : CircuitStructure N // rearrangeStructure σ (reverseStructure S) = S} := by
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S, by
          simpa [MulAction.mem_fixedBy, smul_rev_right] using hS⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, by
          simpa [MulAction.mem_fixedBy, smul_rev_right] using hS⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  simp_rw [hfix0, hfix1]
  let c1 : Equiv.Perm (Fin 3) := 1
  let c2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let t1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let t3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {c1, c2, c3, t1, t2, t3} := by
    decide
  have hsum6 (f : Equiv.Perm (Fin 3) → ℕ) :
      ∑ σ : Equiv.Perm (Fin 3), f σ = f c1 + f c2 + f c3 + f t1 + f t2 + f t3 := by
    rw [huniv]
    simp only [Finset.sum_insert (by decide : c1 ∉ ({c2, c3, t1, t2, t3} : Finset _)),
      Finset.sum_insert (by decide : c2 ∉ ({c3, t1, t2, t3} : Finset _)),
      Finset.sum_insert (by decide : c3 ∉ ({t1, t2, t3} : Finset _)),
      Finset.sum_insert (by decide : t1 ∉ ({t2, t3} : Finset _)),
      Finset.sum_insert (by decide : t2 ∉ ({t3} : Finset _)),
      Finset.sum_singleton]
    ring
  rw [hsum6, hsum6]
  have h0_c1 : Fintype.card {S : CircuitStructure N // rearrangeStructure c1 S = S} = 3 ^ N := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair c1 p = p} = 3 := by decide
    rw [hcard]
  have h0_c2 : Fintype.card {S : CircuitStructure N // rearrangeStructure c2 S = S} = 0 := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair c2 p = p} = 0 := by decide
    rw [hcard, zero_pow (by omega)]
  have h0_c3 : Fintype.card {S : CircuitStructure N // rearrangeStructure c3 S = S} = 0 := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair c3 p = p} = 0 := by decide
    rw [hcard, zero_pow (by omega)]
  have h0_t1 : Fintype.card {S : CircuitStructure N // rearrangeStructure t1 S = S} = 1 := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair t1 p = p} = 1 := by decide
    rw [hcard, one_pow]
  have h0_t2 : Fintype.card {S : CircuitStructure N // rearrangeStructure t2 S = S} = 1 := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair t2 p = p} = 1 := by decide
    rw [hcard, one_pow]
  have h0_t3 : Fintype.card {S : CircuitStructure N // rearrangeStructure t3 S = S} = 1 := by
    rw [card_fixedBy_rearrange]
    have hcard : Fintype.card {p : QubitPair3 // rearrangePair t3 p = p} = 1 := by decide
    rw [hcard, one_pow]
  have h1_c1 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure c1 (reverseStructure S) = S} = 3 ^ ((N + 1) / 2) := by
    have hrearr : ∀ S : CircuitStructure N, rearrangeStructure c1 S = S := fun S => by
      funext i; rw [rearrangeStructure_apply]; exact rearrangePair_one (S i)
    simp_rw [hrearr]
    exact card_fixedBy_rev_id N
  have h1_c2 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure c2 (reverseStructure S) = S} = 0 :=
    card_fixedBy_rev_order3 hN c2 (by decide)
  have h1_c3 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure c3 (reverseStructure S) = S} = 0 :=
    card_fixedBy_rev_order3 hN c3 (by decide)
  have h1_t1 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure t1 (reverseStructure S) = S} = 3 ^ (N / 2) :=
    card_fixedBy_rev_invol t1 (by decide) (by decide)
  have h1_t2 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure t2 (reverseStructure S) = S} = 3 ^ (N / 2) :=
    card_fixedBy_rev_invol t2 (by decide) (by decide)
  have h1_t3 : Fintype.card {S : CircuitStructure N //
      rearrangeStructure t3 (reverseStructure S) = S} = 3 ^ (N / 2) :=
    card_fixedBy_rev_invol t3 (by decide) (by decide)
  rw [h0_c1, h0_c2, h0_c3, h0_t1, h0_t2, h0_t3, h1_c1, h1_c2, h1_c3, h1_t1, h1_t2, h1_t3]
  ring

/-- **Theorem 3, Case 1 (`main.tex:1221`)**: For even `N ≥ 2`, the pruned structure space has
exact size `(1 / 12) * 3^N + 3^(N/2 - 1) + 1/4`. -/
theorem theorem_3_pruning_space_size_even {N : ℕ} (hN : 1 ≤ N) (heven : Even N) :
    (prunedSpaceCard N : ℝ) =
      (1 / 12 : ℝ) * (3 : ℝ) ^ N + (3 : ℝ) ^ (N / 2 - 1) + 1 / 4 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have h12 := twelve_mul_prunedSpaceCard (N := k + k) hN
  have hdiv1 : (k + k + 1) / 2 = k := by omega
  have hdiv2 : (k + k) / 2 = k := by omega
  rw [hdiv1, hdiv2] at h12
  have h12R : (12 : ℝ) * (prunedSpaceCard (k + k) : ℝ) =
      (3 : ℝ) ^ (k + k) + 4 * (3 : ℝ) ^ k + 3 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) h12
    push_cast at h; linarith
  have hpow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [hdiv2]
  linarith

/-- **Theorem 3, Case 2 (`main.tex:1272`)**: For odd `N ≥ 1`, the pruned structure space has
exact size `(1 / 12) * 3^N + (1 / 2) * 3^(N/2) + 1/4`. -/
theorem theorem_3_pruning_space_size_odd {N : ℕ} (hodd : Odd N) :
    (prunedSpaceCard N : ℝ) =
      (1 / 12 : ℝ) * (3 : ℝ) ^ N + (1 / 2 : ℝ) * (3 : ℝ) ^ (N / 2) + 1 / 4 := by
  rcases hodd with ⟨k, rfl⟩
  have h12 := twelve_mul_prunedSpaceCard (N := 2 * k + 1) (by omega)
  have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hdiv2 : (2 * k + 1) / 2 = k := by omega
  rw [hdiv1, hdiv2] at h12
  have h12R : (12 : ℝ) * (prunedSpaceCard (2 * k + 1) : ℝ) =
      (3 : ℝ) ^ (2 * k + 1) + (3 : ℝ) ^ (k + 1) + 3 * (3 : ℝ) ^ k + 3 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) h12
    push_cast at h; linarith
  have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
  rw [hdiv2]
  linarith

/-- **Theorem 3 (repaired unified statement, `main.tex:161-164, 1221, 1272`)**: For every `N ≥ 1`,
Algorithm 3 reduces the 3-qubit circuit structure space of size `3^N` to
`(1 / 12) * 3^N + 3^(N/2 - 1) + 1/4` for even `N` and
`(1 / 12) * 3^N + (1 / 2) * 3^(N/2) + 1/4` for odd `N`. -/
theorem theorem_3_pruning_space_size {N : ℕ} (hN : 1 ≤ N) :
    (prunedSpaceCard N : ℝ) =
      (1 / 12 : ℝ) * (3 : ℝ) ^ N +
      (if Even N then (3 : ℝ) ^ (N / 2 - 1) else (1 / 2 : ℝ) * (3 : ℝ) ^ (N / 2)) +
      1 / 4 := by
  split_ifs with heven
  · exact theorem_3_pruning_space_size_even hN heven
  · exact theorem_3_pruning_space_size_odd (Nat.not_even_iff_odd.mp heven)

/-- **Theorem 3 (asymptotic ratio, `main.tex:162, 1278`)**: The ratio of the pruned circuit
structure space to `3^N` converges to `1 / 12` as `N → ∞`. -/
theorem theorem_3_pruning_asymptotic :
    Filter.Tendsto (fun N : ℕ => (prunedSpaceCard N : ℝ) / (3 : ℝ) ^ N)
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  have h_inv_pow : Filter.Tendsto (fun N : ℕ => (1 / 3 : ℝ) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h_half_pow : Filter.Tendsto (fun N : ℕ => (1 / 3 : ℝ) ^ (N / 2)) Filter.atTop (nhds 0) := by
    refine h_inv_pow.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨2 * b, fun n hn => by omega⟩
  have h_upper : Filter.Tendsto
      (fun N : ℕ => (1 / 12 : ℝ) + (1 / 3 : ℝ) ^ (N / 2) + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ N)
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 / 12 : ℝ))).add h_half_pow
    have h2 := h.add ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul h_inv_pow)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    rw [theorem_3_pruning_space_size hN]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
    have hmid_nn : 0 ≤ (if Even N then (3 : ℝ) ^ (N / 2 - 1)
        else (1 / 2 : ℝ) * (3 : ℝ) ^ (N / 2)) := by
      split_ifs <;> positivity
    rw [le_div_iff₀ h3pos]
    nlinarith
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    rw [theorem_3_pruning_space_size hN]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
    have hmid_le : (if Even N then (3 : ℝ) ^ (N / 2 - 1)
        else (1 / 2 : ℝ) * (3 : ℝ) ^ (N / 2)) ≤ (3 : ℝ) ^ ((N + 1) / 2) := by
      split_ifs
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · have hle : (3 : ℝ) ^ (N / 2) ≤ (3 : ℝ) ^ ((N + 1) / 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (N / 2) by positivity]
    have hpow_mul : (3 : ℝ) ^ ((N + 1) / 2) * (1 / 3 : ℝ) ^ N ≤ (1 / 3 : ℝ) ^ (N / 2) := by
      rw [one_div, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h3pos, inv_mul_eq_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (N / 2)), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ h3pos]
    have hmul : ((1 / 12 : ℝ) + (1 / 3 : ℝ) ^ (N / 2) + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ N) *
        (3 : ℝ) ^ N =
        (1 / 12 : ℝ) * (3 : ℝ) ^ N + (1 / 3 : ℝ) ^ (N / 2) * (3 : ℝ) ^ N + 1 / 4 := by
      have hinv : (1 / 3 : ℝ) ^ N * (3 : ℝ) ^ N = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (1 / 4 : ℝ) * hinv
    rw [hmul]
    have hmid_le2 : (3 : ℝ) ^ ((N + 1) / 2) ≤ (1 / 3 : ℝ) ^ (N / 2) * (3 : ℝ) ^ N := by
      have h := mul_le_mul_of_nonneg_right hpow_mul (le_of_lt h3pos)
      have hinv : (1 / 3 : ℝ) ^ N * (3 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
      rw [mul_assoc, hinv, mul_one] at h
      exact h
    linarith

/-! ### Case-1 counterexamples refuting the literal merged formula of `main.tex:162` at odd `N` -/

/-- **Counterexample to the literal merged Theorem 3 formula (`main.tex:162`) at `N = 1`**:
The exact pruned space size for `N = 1` is `1`, whereas the merged formula
`(1 / 12) * 3^N + 3^⌊(N-1)/2⌋ + 1/4` evaluates to `3 / 2`. -/
theorem theorem_3_literal_fails_at_one :
    prunedSpaceCard 1 = 1 ∧
      (prunedSpaceCard 1 : ℝ) ≠ (1 / 12 : ℝ) * (3 : ℝ) ^ 1 + (3 : ℝ) ^ ((1 - 1) / 2) + 1 / 4 := by
  have hodd := theorem_3_pruning_space_size_odd (N := 1) ⟨0, rfl⟩
  norm_num at hodd
  have h1 : prunedSpaceCard 1 = 1 := by exact_mod_cast hodd
  refine ⟨h1, ?_⟩
  rw [h1]; norm_num

/-- **Counterexample to the literal merged Theorem 3 formula (`main.tex:162`) at `N = 3`**:
The exact pruned space size for `N = 3` is `4`, whereas the merged formula
`(1 / 12) * 3^N + 3^⌊(N-1)/2⌋ + 1/4` evaluates to `11 / 2`. -/
theorem theorem_3_literal_fails_at_three :
    prunedSpaceCard 3 = 4 ∧
      (prunedSpaceCard 3 : ℝ) ≠ (1 / 12 : ℝ) * (3 : ℝ) ^ 3 + (3 : ℝ) ^ ((3 - 1) / 2) + 1 / 4 := by
  have hodd := theorem_3_pruning_space_size_odd (N := 3) ⟨1, rfl⟩
  norm_num at hodd
  have h4 : prunedSpaceCard 3 = 4 := by exact_mod_cast hodd
  refine ⟨h4, ?_⟩
  rw [h4]; norm_num

/-! ### Non-degenerate witnesses for pruning structures and equivalence predicates -/

/-- Non-degenerate witness on the Fig. 4 circuit structure `(0,1), (1,2), (0,2)` and a 1-`SQiSW`
structure: distinct pruning-equivalent structures are both Toffoli- and `SU(8)`-error-equivalent,
and `place (wire2 0 1 _) sqisw` is realized exactly (zero error) by the 1-gate structure. -/
theorem pruning_non_vacuity_witnesses :
    ∃ (S₁ S₂ : CircuitStructure 3),
      S₁ ≠ S₂ ∧
      PruningEquiv S₁ S₂ ∧
      NumericallyEquiv {Cslib.Quantum.Gate.toffoli} S₁ S₂ ∧
      ErrorEquiv targetSU8 S₁ S₂ ∧
      RealizableByStructure (fun _ : Fin 1 => QubitPair3.p01)
        (Cslib.Quantum.place (wire2 (0 : Fin 3) 1 (by decide)) sqisw) ∧
      ApproxRealizableByStructure (fun _ : Fin 1 => QubitPair3.p01)
        (Cslib.Quantum.place (wire2 (0 : Fin 3) 1 (by decide)) sqisw) 0 := by
  let S₁ : CircuitStructure 3 := ![.p01, .p12, .p02]
  let S₂ : CircuitStructure 3 := rearrangeStructure (Equiv.swap (0 : Fin 3) 1) S₁
  have hne : S₁ ≠ S₂ := by
    intro h
    have h1 := congrFun h 1
    simp only [S₁, S₂, rearrangeStructure_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    revert h1; decide
  have heq : PruningEquiv S₁ S₂ := by
    rw [pruningEquiv_iff_orbit]
    refine ⟨(Equiv.swap (0 : Fin 3) 1, 1), ?_⟩
    rw [smul_one_right]
  have hreal : RealizableByStructure (fun _ : Fin 1 => QubitPair3.p01)
      (Cslib.Quantum.place (wire2 (0 : Fin 3) 1 (by decide)) sqisw) := by
    rw [realizableByStructure_iff]
    refine ⟨fun _ _ => 1, ?_⟩
    rw [structureGate_succ, structureGate_zero, Fin.init_def, layerGate_one,
      one_mul, mul_one, QubitPair3.wires_p01]
  have happrox : ApproxRealizableByStructure (fun _ : Fin 1 => QubitPair3.p01)
      (Cslib.Quantum.place (wire2 (0 : Fin 3) 1 (by decide)) sqisw) 0 := by
    rw [approxRealizableByStructure_iff]
    rw [realizableByStructure_iff] at hreal
    rcases hreal with ⟨θ, hθ⟩
    exact ⟨θ, by rw [hθ, circuitError_self]⟩
  exact ⟨S₁, S₂, hne, heq, numericallyEquiv_toffoli_of_pruningEquiv heq,
    errorEquiv_su8_of_pruningEquiv heq, hreal, happrox⟩

end Papers.arxiv_2412_14828
