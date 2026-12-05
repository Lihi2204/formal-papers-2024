module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01758.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal

/-!
# Weakly $n$-ary $S$-Primary Hyperideals: Closure Operations and Radical Primeness

This module proves the closure properties and radical primeness theorems for both existential
(`IsWeaklyNArySPrimary`) and strict (`IsStrictWeaklyNArySPrimary`) weakly $n$-ary $S$-primary
hyperideals in a commutative Krasner $(m, n)$-hyperring (`CommKrasnerMNHyperring A m n`),
following Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`, Section 3),
under standard Lean axioms:

1. **Binary and finite intersections**: `inf_isWeaklyNArySPrimary` and
   `inf_isStrictWeaklyNArySPrimary` (`Q ⊓ P` when `P ∩ S` is nonempty), together with
   `iInf_isWeaklyNArySPrimary` and `iInf_isStrictWeaklyNArySPrimary` (`⨅ j, Qs j` when all
   `(Qs j).rad` coincide).
2. **$n$-ary hyperideal products**: `naryProd_isWeaklyNArySPrimary`,
   `naryProd_isStrictWeaklyNArySPrimary`, and their $(n - 1)$-prefix convenience corollaries
   `naryProd_snoc_isWeaklyNArySPrimary` and `naryProd_snoc_isStrictWeaklyNArySPrimary`.
3. **Primeness of the radical when `⊥` is $S$-primary**:
   `IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two` (for binary multiplication `n = 2`) and
   `IsStrictWeaklyNArySPrimary.rad_isNArySPrime` (for arbitrary arity `n ≥ 2`, via
   `IsStrictWeaklyNArySPrimary.isStrictNArySPrimary`).
4. **Multiplicative subsets and colon hyperideals**: `isWeaklyNArySPrimary_of_subset` and
   `isStrictWeaklyNArySPrimary_of_subset` under `S ⊆ T`, and `isWeaklyNArySPrimary_of_colon` and
   `isStrictWeaklyNArySPrimary_of_colon` from weakly $n$-ary primary colon hyperideals `Q.colon s`.

## Main declarations

- `Papers.arxiv_2408_01758.inf_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.inf_isStrictWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.naryProd_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.naryProd_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.naryProd_snoc_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.naryProd_snoc_isStrictWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two`,
  `Papers.arxiv_2408_01758.IsStrictWeaklyNArySPrimary.isStrictNArySPrimary`,
  `Papers.arxiv_2408_01758.IsStrictWeaklyNArySPrimary.rad_isNArySPrime`
- `Papers.arxiv_2408_01758.iInf_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.iInf_isStrictWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_of_subset`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_of_subset`
- `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_of_colon`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_of_colon`

## Source correspondence

- `main.tex`: Proposition 3.5,
  Proposition 3.6, Theorem 3.8, Proposition 3.9,
  Proposition 3.10, and Proposition 3.12 (lines 212–333).

## Formalization Notes

Theorem 3.8 holds for `n = 2` in the existential formulation
(`IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two`) and for all `n ≥ 2` in the strict
formulation (`IsStrictWeaklyNArySPrimary.rad_isNArySPrime`); the existential claim for `n ≥ 3`
does not hold in general.
-/

public section

namespace Papers.arxiv_2408_01758

open CanonicalNAryHypergroup CommKrasnerMNHyperring _root_.MNHyperideal

section ClosureAndRadical

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {P Q : MNHyperideal A} {S T : Set A}

private lemma hmul_oneSlot_mem (hS : IsNAryMultiplicative S) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    hmul (NAry.oneSlot n x y) ∈ S :=
  hS.2 _ fun j ↦ by
    rw [NAry.oneSlot_apply]
    split_ifs <;> assumption

private lemma hmul_update_mulTwo (a : Fin n → A) (i : Fin n) (u s : A) :
    hmul (Function.update a i (mulTwo u s)) = mulTwo u (hmul (Function.update a i s)) := by
  rw [hmul_update, mulTwo_assoc, ← hmul_update]

/-! ### Binary Intersection with a Hyperideal Meeting `S` -/

private lemma inf_branch {u s : A} (hu : u ∈ P) (hsu : mulTwo s u = mulTwo u s)
    (a : Fin n → A) (i : Fin n)
    (hi : mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad) :
    mulTwo (mulTwo s u) (a i) ∈ Q ⊓ P ∨
      hmul (Function.update a i (mulTwo s u)) ∈ (Q ⊓ P).rad := by
  rcases hi with hQai | hRad
  · refine Or.inl ?_
    rw [hsu, mulTwo_assoc, mem_inf]
    exact ⟨Q.mulTwo_mem u hQai, P.mulTwo_mem_right (mulTwo s (a i)) hu⟩
  · refine Or.inr ?_
    rw [hsu, hmul_update_mulTwo, rad_inf, mem_inf]
    exact ⟨Q.rad.mulTwo_mem u hRad, P.rad.mulTwo_mem_right _ (le_rad P hu)⟩

/-- If `Q` is weakly `n`-ary `S`-primary over an `n`-ary multiplicative set `S` and `P` meets `S`,
then `Q ⊓ P` is weakly `n`-ary `S`-primary. -/
theorem inf_isWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    (hQ : IsWeaklyNArySPrimary Q S) (hPS : ((P : Set A) ∩ S).Nonempty) :
    IsWeaklyNArySPrimary (Q ⊓ P) S := by
  rcases isWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hs, hQ'⟩
  rcases hPS with ⟨t, htP, htS⟩
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let u : A := hmul (Function.update (fun _ ↦ t) i₀ 1)
  have huP : u ∈ P := P.hmul_mem i₁ _ (by simpa [hi10] using htP)
  have hs'eq : hmul (NAry.oneSlot n s t) = mulTwo s u := by
    have hone : NAry.oneSlot n s t = Function.update (fun _ ↦ t) i₀ s := by
      ext j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp [i₀]
      · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [i₀, hj, NAry.oneSlot_of_ne_zero s t hj0]
    rw [hone, hmul_update]
  have hs'mem : mulTwo s u ∈ S := hs'eq ▸ hmul_oneSlot_mem hS hs htS
  refine isWeaklyNArySPrimary_iff.mpr ⟨?_, mulTwo s u, hs'mem, fun a ha0 haQP ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hxS ↦
      Set.disjoint_left.mp hdisj (mem_inf.mp hx).1 hxS
  · obtain ⟨i, hi⟩ := hQ' a ha0 (mem_inf.mp haQP).1
    exact ⟨i, inf_branch huP (mulTwo_comm s u) a i hi⟩

/-- If `Q` is strictly weakly `n`-ary `S`-primary over an `n`-ary multiplicative set `S` and `P`
meets `S`, then `Q ⊓ P` is strictly weakly `n`-ary `S`-primary. -/
theorem inf_isStrictWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    (hQ : IsStrictWeaklyNArySPrimary Q S) (hPS : ((P : Set A) ∩ S).Nonempty) :
    IsStrictWeaklyNArySPrimary (Q ⊓ P) S := by
  rcases isStrictWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hs, hQ'⟩
  rcases hPS with ⟨t, htP, htS⟩
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let u : A := hmul (Function.update (fun _ ↦ t) i₀ 1)
  have huP : u ∈ P := P.hmul_mem i₁ _ (by simpa [hi10] using htP)
  have hs'eq : hmul (NAry.oneSlot n s t) = mulTwo s u := by
    have hone : NAry.oneSlot n s t = Function.update (fun _ ↦ t) i₀ s := by
      ext j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp [i₀]
      · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [i₀, hj, NAry.oneSlot_of_ne_zero s t hj0]
    rw [hone, hmul_update]
  have hs'mem : mulTwo s u ∈ S := hs'eq ▸ hmul_oneSlot_mem hS hs htS
  refine isStrictWeaklyNArySPrimary_iff.mpr ⟨?_, mulTwo s u, hs'mem, fun a ha0 haQP i ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hxS ↦
      Set.disjoint_left.mp hdisj (mem_inf.mp hx).1 hxS
  · exact inf_branch huP (mulTwo_comm s u) a i (hQ' a ha0 (mem_inf.mp haQP).1 i)

/-! ### $n$-ary Products of Hyperideals -/

private lemma naryProd_branch {Qs : Fin n → MNHyperideal A} {i₀ : Fin n} {s : A}
    (t : Fin n → A) (htQ : ∀ j : Fin n, j ≠ i₀ → t j ∈ Qs j)
    (a : Fin n → A) (i : Fin n)
    (hi : mulTwo s (a i) ∈ Qs i₀ ∨ hmul (Function.update a i s) ∈ (Qs i₀).rad) :
    let v := Function.update t i₀ 1
    let s' := mulTwo s (hmul v)
    mulTwo s' (a i) ∈ MNHyperideal.naryProd Qs ∨
      hmul (Function.update a i s') ∈ (MNHyperideal.naryProd Qs).rad := by
  intro v s'
  rcases hi with hQai | hRad
  · refine Or.inl ?_
    have hmul_eq : mulTwo s' (a i) = hmul (Function.update v i₀ (mulTwo s (a i))) := by
      symm
      dsimp only [s', v]
      rw [hmul_update, Function.update_idem, mulTwo_assoc,
        mulTwo_comm (a i) (hmul (Function.update t i₀ 1)), ← mulTwo_assoc]
    rw [hmul_eq]
    refine hmul_mem_naryProd fun j ↦ ?_
    rcases eq_or_ne j i₀ with rfl | hj
    · simpa using hQai
    · simpa [v, hj] using htQ j hj
  · refine Or.inr ?_
    have hs'eq : s' = mulTwo (hmul v) s := mulTwo_comm s (hmul v)
    rw [hs'eq, hmul_update_mulTwo, rad_naryProd, mem_iInf]
    intro j
    rcases eq_or_ne j i₀ with rfl | hj
    · exact (Qs j).rad.mulTwo_mem (hmul v) hRad
    · have hvj : v j ∈ Qs j := by simpa [v, hj] using htQ j hj
      exact (Qs j).rad.mulTwo_mem_right _ (le_rad (Qs j) ((Qs j).hmul_mem j v hvj))

/-- If `Qs i₀` is weakly `n`-ary `S`-primary over an `n`-ary multiplicative set `S` and every
other factor `Qs j` (`j ≠ i₀`) meets `S`, then `MNHyperideal.naryProd Qs` is weakly `n`-ary
`S`-primary. -/
theorem naryProd_isWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin n → MNHyperideal A} (i₀ : Fin n) (hQi₀ : IsWeaklyNArySPrimary (Qs i₀) S)
    (hQs : ∀ j : Fin n, j ≠ i₀ → ((Qs j : Set A) ∩ S).Nonempty) :
    IsWeaklyNArySPrimary (MNHyperideal.naryProd Qs) S := by
  rcases isWeaklyNArySPrimary_iff.mp hQi₀ with ⟨hdisj, s, hs, hQ'⟩
  let t : Fin n → A := fun j ↦ if hj : j = i₀ then s else (hQs j hj).choose
  have htS : ∀ j, t j ∈ S := fun j ↦ by
    by_cases hj : j = i₀
    · simpa [t, hj] using hs
    · simpa [t, hj] using (hQs j hj).choose_spec.2
  have htQ : ∀ j : Fin n, j ≠ i₀ → t j ∈ Qs j := fun j hj ↦ by
    simpa [t, hj] using (hQs j hj).choose_spec.1
  let v : Fin n → A := Function.update t i₀ 1
  have ht_upd : t = Function.update v i₀ s := by
    ext j
    rcases eq_or_ne j i₀ with rfl | hj
    · simp [t]
    · simp [v, hj]
  have hs'eq : hmul t = mulTwo s (hmul v) := by
    conv_lhs => rw [ht_upd, hmul_update]
    simp [v]
  have hs'mem : mulTwo s (hmul v) ∈ S := hs'eq ▸ hS.2 t htS
  refine isWeaklyNArySPrimary_iff.mpr ⟨?_, mulTwo s (hmul v), hs'mem, fun a ha0 haP ↦ ?_⟩
  · exact hdisj.mono_left
      (SetLike.coe_subset_coe.mpr ((naryProd_le_iInf Qs).trans (iInf_le Qs i₀)))
  · have haQi₀ : hmul a ∈ Qs i₀ := (naryProd_le_iInf Qs).trans (iInf_le Qs i₀) haP
    obtain ⟨i, hi⟩ := hQ' a ha0 haQi₀
    exact ⟨i, naryProd_branch t htQ a i hi⟩

/-- If `Qs i₀` is strictly weakly `n`-ary `S`-primary over an `n`-ary multiplicative set `S` and
every other factor `Qs j` (`j ≠ i₀`) meets `S`, then `MNHyperideal.naryProd Qs` is strictly weakly
`n`-ary `S`-primary. -/
theorem naryProd_isStrictWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin n → MNHyperideal A} (i₀ : Fin n) (hQi₀ : IsStrictWeaklyNArySPrimary (Qs i₀) S)
    (hQs : ∀ j : Fin n, j ≠ i₀ → ((Qs j : Set A) ∩ S).Nonempty) :
    IsStrictWeaklyNArySPrimary (MNHyperideal.naryProd Qs) S := by
  rcases isStrictWeaklyNArySPrimary_iff.mp hQi₀ with ⟨hdisj, s, hs, hQ'⟩
  let t : Fin n → A := fun j ↦ if hj : j = i₀ then s else (hQs j hj).choose
  have htS : ∀ j, t j ∈ S := fun j ↦ by
    by_cases hj : j = i₀
    · simpa [t, hj] using hs
    · simpa [t, hj] using (hQs j hj).choose_spec.2
  have htQ : ∀ j : Fin n, j ≠ i₀ → t j ∈ Qs j := fun j hj ↦ by
    simpa [t, hj] using (hQs j hj).choose_spec.1
  let v : Fin n → A := Function.update t i₀ 1
  have ht_upd : t = Function.update v i₀ s := by
    ext j
    rcases eq_or_ne j i₀ with rfl | hj
    · simp [t]
    · simp [v, hj]
  have hs'eq : hmul t = mulTwo s (hmul v) := by
    conv_lhs => rw [ht_upd, hmul_update]
    simp [v]
  have hs'mem : mulTwo s (hmul v) ∈ S := hs'eq ▸ hS.2 t htS
  refine isStrictWeaklyNArySPrimary_iff.mpr ⟨?_, mulTwo s (hmul v), hs'mem, fun a ha0 haP i ↦ ?_⟩
  · exact hdisj.mono_left
      (SetLike.coe_subset_coe.mpr ((naryProd_le_iInf Qs).trans (iInf_le Qs i₀)))
  · have haQi₀ : hmul a ∈ Qs i₀ := (naryProd_le_iInf Qs).trans (iInf_le Qs i₀) haP
    exact naryProd_branch t htQ a i (hQ' a ha0 haQi₀ i)

/-- Convenience `(n - 1)`-prefix corollary of `naryProd_isWeaklyNArySPrimary` placing `Q` at the
last coordinate `n - 1`. -/
theorem naryProd_snoc_isWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin (n - 1) → MNHyperideal A} {Q : MNHyperideal A}
    (hQ : IsWeaklyNArySPrimary Q S) (hQs : ∀ j : Fin (n - 1), ((Qs j : Set A) ∩ S).Nonempty) :
    IsWeaklyNArySPrimary
      (MNHyperideal.naryProd (fun j : Fin n ↦ if hj : j.val < n - 1 then Qs ⟨j.val, hj⟩ else Q))
      S := by
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hi₀ : ¬ i₀.val < n - 1 := by simp [i₀]
  refine naryProd_isWeaklyNArySPrimary hS i₀ (by simpa [hi₀] using hQ) fun j hj ↦ ?_
  have hjlt : j.val < n - 1 := by
    have hjne : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    omega
  simpa [hjlt] using hQs ⟨j.val, hjlt⟩

/-- Convenience `(n - 1)`-prefix corollary of `naryProd_isStrictWeaklyNArySPrimary` placing `Q` at
the last coordinate `n - 1`. -/
theorem naryProd_snoc_isStrictWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin (n - 1) → MNHyperideal A} {Q : MNHyperideal A}
    (hQ : IsStrictWeaklyNArySPrimary Q S)
    (hQs : ∀ j : Fin (n - 1), ((Qs j : Set A) ∩ S).Nonempty) :
    IsStrictWeaklyNArySPrimary
      (MNHyperideal.naryProd (fun j : Fin n ↦ if hj : j.val < n - 1 then Qs ⟨j.val, hj⟩ else Q))
      S := by
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hi₀ : ¬ i₀.val < n - 1 := by simp [i₀]
  refine naryProd_isStrictWeaklyNArySPrimary hS i₀ (by simpa [hi₀] using hQ) fun j hj ↦ ?_
  have hjlt : j.val < n - 1 := by
    have hjne : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    omega
  simpa [hjlt] using hQs ⟨j.val, hjlt⟩

/-! ### Primeness of the Radical when `⊥` is $S$-Primary -/

private lemma mulTwo_rad_of_mpow_succ_rad {r t x : A} {u' : ℕ}
    (h : mulTwo r (mpow x (u' + 1)) ∈ Q.rad) : mulTwo (mulTwo r t) x ∈ Q.rad := by
  rw [← rad_rad Q]
  refine mem_rad_iff.mpr ⟨u' + 1, by omega, ?_⟩
  rw [← mulTwo_mpow, ← mulTwo_mpow, mpow_succ r u']
  have heq : mulTwo (mulTwo (mulTwo (mpow r u') r) (mpow t (u' + 1))) (mpow x (u' + 1)) =
      mulTwo (mulTwo (mpow r u') (mpow t (u' + 1))) (mulTwo r (mpow x (u' + 1))) := by
    rw [mulTwo_assoc (mpow r u') r (mpow t (u' + 1)),
      mulTwo_comm r (mpow t (u' + 1)), ← mulTwo_assoc (mpow r u') (mpow t (u' + 1)) r,
      mulTwo_assoc]
  rw [heq]
  exact Q.rad.mulTwo_mem _ h

/-- If multiplication is binary (`n = 2`), `S` is `2`-ary multiplicative, `⊥` is `2`-ary
`S`-primary, and `Q` is weakly `2`-ary `S`-primary, then `Q.rad` is `2`-ary `S`-prime. -/
theorem IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two (hn : n = 2)
    (hS : IsNAryMultiplicative S) (hbot : (⊥ : MNHyperideal A).IsNArySPrimary S)
    (hQ : IsWeaklyNArySPrimary Q S) : Q.rad.IsNArySPrime S := by
  subst hn
  rcases hbot with ⟨_, s₀, hs₀, hbot'⟩
  rcases (isWeaklyNArySPrimary_iff_mulTwo_of_eq_two rfl).mp hQ with ⟨hdisj, s₁, hs₁, hQ2⟩
  let s : A := mulTwo s₀ s₁
  have hs : s ∈ S := by
    have h2eq : NAry.twoSlot 2 s₀ s₁ 1 = NAry.oneSlot 2 s₀ s₁ := by
      ext j
      rw [NAry.twoSlot_apply, NAry.oneSlot_apply]
      split_ifs <;> first | rfl | omega
    change mulTwo s₀ s₁ ∈ S
    rw [mulTwo_def, h2eq]
    exact hmul_oneSlot_mem hS hs₀ hs₁
  refine isNArySPrime_of_mulTwo hS (disjoint_rad_of_disjoint hS hdisj) hs fun a b hab ↦ ?_
  obtain ⟨u, hu, huab⟩ := mem_rad_iff.mp hab
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  rw [← mulTwo_mpow] at huab
  by_cases h0 : mulTwo (mpow a (u' + 1)) (mpow b (u' + 1)) = 0
  · have hmem0 : hmul (NAry.twoSlot 2 (mpow a (u' + 1)) (mpow b (u' + 1)) 1) ∈
        (⊥ : MNHyperideal A) := by
      rw [← mulTwo_def, mem_bot]; exact h0
    obtain ⟨i, hi⟩ := hbot' (NAry.twoSlot 2 (mpow a (u' + 1)) (mpow b (u' + 1)) 1) hmem0
    have hrad0 : mulTwo s₀ (mpow a (u' + 1)) ∈ Q.rad ∨
        mulTwo s₀ (mpow b (u' + 1)) ∈ Q.rad := by
      rcases eq_or_ne i.val 0 with hi0 | hi0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hupd : Function.update (NAry.twoSlot 2 (mpow a (u' + 1)) (mpow b (u' + 1)) 1)
            ⟨0, by omega⟩ s₀ = NAry.twoSlot 2 s₀ (mpow b (u' + 1)) 1 := by
          ext j; rw [NAry.twoSlot_apply]
          rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
          · simp
          · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
            rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj']
        rw [hieq, NAry.twoSlot_mk_zero, hupd, ← mulTwo_def] at hi
        rcases hi with ha0 | hb0
        · exact Or.inl (rad_mono bot_le (le_rad ⊥ ha0))
        · exact Or.inr (rad_mono bot_le hb0)
      · have hi1 : i.val = 1 := by omega
        have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hupd : Function.update (NAry.twoSlot 2 (mpow a (u' + 1)) (mpow b (u' + 1)) 1)
            ⟨1, by omega⟩ s₀ = NAry.twoSlot 2 (mpow a (u' + 1)) s₀ 1 := by
          ext j; rw [NAry.twoSlot_apply]
          rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
          · simp
          · have hj' : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
            have hj0 : j.val = 0 := by omega
            rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj0]
        rw [hieq, NAry.twoSlot_mk_one, hupd, ← mulTwo_def, mulTwo_comm _ s₀] at hi
        rcases hi with hb0 | ha0
        · exact Or.inr (rad_mono bot_le (le_rad ⊥ hb0))
        · exact Or.inl (rad_mono bot_le ha0)
    exact hrad0.imp (mulTwo_rad_of_mpow_succ_rad (t := s₁))
      (mulTwo_rad_of_mpow_succ_rad (t := s₁))
  · rcases hQ2 _ _ h0 huab with ha1 | hb1
    · exact Or.inl (by
        simpa [s, mulTwo_comm s₀ s₁] using mulTwo_rad_of_mpow_succ_rad (t := s₀) ha1)
    · exact Or.inr (by
        simpa [s, mulTwo_comm s₀ s₁] using mulTwo_rad_of_mpow_succ_rad (t := s₀) hb1)

/-- If `S` is `n`-ary multiplicative, `⊥` is strictly `n`-ary `S`-primary, and `Q` is strictly
weakly `n`-ary `S`-primary, then `Q` is strictly `n`-ary `S`-primary. -/
theorem IsStrictWeaklyNArySPrimary.isStrictNArySPrimary (hS : IsNAryMultiplicative S)
    (hbot : (⊥ : MNHyperideal A).IsStrictNArySPrimary S)
    (hQ : IsStrictWeaklyNArySPrimary Q S) : Q.IsStrictNArySPrimary S := by
  rcases isStrictNArySPrimary_iff_mulTwo.mp hbot with ⟨_, s₀, hs₀, hbot2⟩
  rcases isStrictWeaklyNArySPrimary_iff_mulTwo.mp hQ with ⟨hdisj, s₁, hs₁, hQ2⟩
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let t : A := hmul (NAry.oneSlot n s₁ s₀)
  have htS : t ∈ S := hmul_oneSlot_mem hS hs₁ hs₀
  let u₁ : A := hmul (Function.update (fun _ ↦ s₀) i₀ 1)
  have ht₁ : t = mulTwo u₁ s₁ := by
    have hone : NAry.oneSlot n s₁ s₀ = Function.update (fun _ ↦ s₀) i₀ s₁ := by
      ext j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp [i₀]
      · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [i₀, hj, NAry.oneSlot_of_ne_zero s₁ s₀ hj0]
    change hmul (NAry.oneSlot n s₁ s₀) = _
    rw [hone, hmul_update, mulTwo_comm]
  let u₀ : A := hmul (Function.update (NAry.oneSlot n s₁ s₀) i₁ 1)
  have ht₀ : t = mulTwo u₀ s₀ := by
    have hone : NAry.oneSlot n s₁ s₀ = Function.update (NAry.oneSlot n s₁ s₀) i₁ s₀ := by
      ext j
      rcases eq_or_ne j i₁ with rfl | hj
      · simp [i₁]
      · simp [hj]
    change hmul (NAry.oneSlot n s₁ s₀) = _
    rw [hone, hmul_update, mulTwo_comm]
  refine isStrictNArySPrimary_iff_mulTwo.mpr ⟨hdisj, t, htS, fun a b hab ↦ ?_⟩
  by_cases hab0 : mulTwo a b = 0
  · rcases hbot2 a b (mem_bot.mpr hab0) with hbot_a | hbot_b
    · exact Or.inl ((bot_le : (⊥ : MNHyperideal A) ≤ Q)
        (by rw [ht₀, mulTwo_assoc]; exact (⊥ : MNHyperideal A).mulTwo_mem u₀ hbot_a))
    · exact Or.inr (rad_mono bot_le
        (by rw [ht₀, mulTwo_assoc]; exact (⊥ : MNHyperideal A).rad.mulTwo_mem u₀ hbot_b))
  · rcases hQ2 a b hab0 hab with ha | hb
    · exact Or.inl (by rw [ht₁, mulTwo_assoc]; exact Q.mulTwo_mem u₁ ha)
    · exact Or.inr (by rw [ht₁, mulTwo_assoc]; exact Q.rad.mulTwo_mem u₁ hb)

/-- If `S` is `n`-ary multiplicative, `⊥` is strictly `n`-ary `S`-primary, and `Q` is strictly
weakly `n`-ary `S`-primary, then `Q.rad` is `n`-ary `S`-prime. -/
theorem IsStrictWeaklyNArySPrimary.rad_isNArySPrime (hS : IsNAryMultiplicative S)
    (hbot : (⊥ : MNHyperideal A).IsStrictNArySPrimary S)
    (hQ : IsStrictWeaklyNArySPrimary Q S) : Q.rad.IsNArySPrime S :=
  (hQ.isStrictNArySPrimary hS hbot).rad_isNArySPrime hS

/-! ### Finite Intersections with Equal Radicals -/

private lemma rad_eq_rad_iInf {Qs : Fin n → MNHyperideal A}
    (hrad : ∀ j k : Fin n, (Qs j).rad = (Qs k).rad) (h : Fin n) :
    (Qs h).rad = (⨅ j, Qs j).rad := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (two_le_mul A)
  rw [rad_iInf_fin hn1 Qs]
  refine le_antisymm (le_iInf fun j ↦ (hrad h j).le) (iInf_le _ h)

/-- If `Qs : Fin n → MNHyperideal A` is a family of weakly `n`-ary `S`-primary hyperideals over
an `n`-ary multiplicative set `S` whose radicals all coincide, then `⨅ j, Qs j` is weakly `n`-ary
`S`-primary. -/
theorem iInf_isWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin n → MNHyperideal A} (hQs : ∀ j : Fin n, IsWeaklyNArySPrimary (Qs j) S)
    (hrad : ∀ j k : Fin n, (Qs j).rad = (Qs k).rad) :
    IsWeaklyNArySPrimary (⨅ j, Qs j) S := by
  choose t htS htQ using fun j ↦ (isWeaklyNArySPrimary_iff.mp (hQs j)).2
  let s : A := hmul t
  have hs : s ∈ S := hS.2 t htS
  have hn : 2 ≤ n := two_le_mul A
  let h₀ : Fin n := ⟨0, by omega⟩
  refine isWeaklyNArySPrimary_iff.mpr ⟨?_, s, hs, fun a ha0 haQ ↦ ?_⟩
  · exact (hQs h₀).disjoint.mono_left (SetLike.coe_subset_coe.mpr (iInf_le Qs h₀))
  · obtain ⟨i, hi⟩ := htQ h₀ a ha0 (mem_iInf.mp haQ h₀)
    have hs_eq : s = mulTwo (hmul (Function.update t h₀ 1)) (t h₀) := by
      dsimp only [s]
      conv_lhs => rw [← Function.update_eq_self h₀ t, hmul_update, mulTwo_comm]
    rcases hi with hQai | hRad
    · let i' : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi'ne : i' ≠ i := by
        intro heq
        by_cases hiz : i.val = 0
        · have : i'.val = 1 := by simp [i', hiz]
          rw [heq] at this; omega
        · have : i'.val = 0 := by simp [i', hiz]
          rw [heq] at this; exact hiz this
      refine ⟨i', Or.inr ?_⟩
      let b : Fin n → A := Function.update a i' 1
      have hbi : b i = a i := by simp [b, hi'ne.symm]
      have hmul_b : hmul b = mulTwo (a i) (hmul (Function.update b i 1)) := by
        conv_lhs => rw [← Function.update_eq_self i b, hbi, hmul_update]
      have hmul_upd : hmul (Function.update a i' s) =
          mulTwo (mulTwo (hmul (Function.update t h₀ 1)) (hmul (Function.update b i 1)))
            (mulTwo (t h₀) (a i)) := by
        rw [hmul_update, show Function.update a i' 1 = b from rfl, hmul_b, hs_eq]
        rw [mulTwo_assoc (hmul (Function.update t h₀ 1)) (t h₀),
          ← mulTwo_assoc (t h₀) (a i) (hmul (Function.update b i 1)),
          mulTwo_comm (mulTwo (t h₀) (a i)) (hmul (Function.update b i 1)), ← mulTwo_assoc]
      rw [hmul_upd, ← rad_eq_rad_iInf hrad h₀]
      exact le_rad (Qs h₀) ((Qs h₀).mulTwo_mem _ hQai)
    · refine ⟨i, Or.inr ?_⟩
      rw [hs_eq, hmul_update_mulTwo, ← rad_eq_rad_iInf hrad h₀]
      exact (Qs h₀).rad.mulTwo_mem _ hRad

/-- If `Qs : Fin n → MNHyperideal A` is a family of strictly weakly `n`-ary `S`-primary hyperideals
over an `n`-ary multiplicative set `S` whose radicals all coincide, then `⨅ j, Qs j` is strictly
weakly `n`-ary `S`-primary. -/
theorem iInf_isStrictWeaklyNArySPrimary (hS : IsNAryMultiplicative S)
    {Qs : Fin n → MNHyperideal A} (hQs : ∀ j : Fin n, IsStrictWeaklyNArySPrimary (Qs j) S)
    (hrad : ∀ j k : Fin n, (Qs j).rad = (Qs k).rad) :
    IsStrictWeaklyNArySPrimary (⨅ j, Qs j) S := by
  choose t htS htQ using fun j ↦ (isStrictWeaklyNArySPrimary_iff.mp (hQs j)).2
  let s : A := hmul t
  have hs : s ∈ S := hS.2 t htS
  have hn : 2 ≤ n := two_le_mul A
  let h₀ : Fin n := ⟨0, by omega⟩
  refine isStrictWeaklyNArySPrimary_iff.mpr ⟨?_, s, hs, fun a ha0 haQ i ↦ ?_⟩
  · exact (hQs h₀).disjoint.mono_left (SetLike.coe_subset_coe.mpr (iInf_le Qs h₀))
  · by_cases hmem : mulTwo s (a i) ∈ ⨅ j, Qs j
    · exact Or.inl hmem
    · rw [mem_iInf] at hmem
      push Not at hmem
      obtain ⟨h, hh⟩ := hmem
      have hs_eq : s = mulTwo (hmul (Function.update t h 1)) (t h) := by
        dsimp only [s]
        conv_lhs => rw [← Function.update_eq_self h t, hmul_update, mulTwo_comm]
      have hnot : mulTwo (t h) (a i) ∉ Qs h := fun hmem_h ↦
        hh (by rw [hs_eq, mulTwo_assoc]; exact (Qs h).mulTwo_mem _ hmem_h)
      rcases htQ h a ha0 (mem_iInf.mp haQ h) i with hQai | hRad
      · exact absurd hQai hnot
      · refine Or.inr ?_
        rw [hs_eq, hmul_update_mulTwo, ← rad_eq_rad_iInf hrad h]
        exact (Qs h).rad.mulTwo_mem _ hRad

/-! ### Transfer Along Multiplicative Subsets and Colon Hyperideals -/

/-- If `S ⊆ T` are `n`-ary multiplicative sets such that every `s ∈ T` admits `s' ∈ T` with
`hmul (NAry.oneSlot n s' s) ∈ S`, then any weakly `n`-ary `T`-primary hyperideal `Q` is weakly
`n`-ary `S`-primary. -/
theorem isWeaklyNArySPrimary_of_subset (hST : S ⊆ T) (_hS : IsNAryMultiplicative S)
    (_hT : IsNAryMultiplicative T)
    (hcover : ∀ s ∈ T, ∃ s' ∈ T, hmul (NAry.oneSlot n s' s) ∈ S)
    (hQ : IsWeaklyNArySPrimary Q T) : IsWeaklyNArySPrimary Q S := by
  rcases isWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hsT, hQ'⟩
  obtain ⟨s', _, htS⟩ := hcover s hsT
  have hn : 2 ≤ n := two_le_mul A
  let i₁ : Fin n := ⟨1, by omega⟩
  let u : A := hmul (Function.update (NAry.oneSlot n s' s) i₁ 1)
  have hteq : hmul (NAry.oneSlot n s' s) = mulTwo u s := by
    have hone : NAry.oneSlot n s' s = Function.update (NAry.oneSlot n s' s) i₁ s := by
      ext j
      rcases eq_or_ne j i₁ with rfl | hj
      · simp [i₁]
      · simp [hj]
    conv_lhs => rw [hone, hmul_update, mulTwo_comm]
  refine isWeaklyNArySPrimary_iff.mpr
    ⟨hdisj.mono_right hST, mulTwo u s, hteq ▸ htS, fun a ha0 haQ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hQ' a ha0 haQ
  refine ⟨i, ?_⟩
  rcases hi with hQai | hRad
  · exact Or.inl (by rw [mulTwo_assoc]; exact Q.mulTwo_mem u hQai)
  · exact Or.inr (by rw [hmul_update_mulTwo]; exact Q.rad.mulTwo_mem u hRad)

/-- If `S ⊆ T` are `n`-ary multiplicative sets such that every `s ∈ T` admits `s' ∈ T` with
`hmul (NAry.oneSlot n s' s) ∈ S`, then any strictly weakly `n`-ary `T`-primary hyperideal `Q` is
strictly weakly `n`-ary `S`-primary. -/
theorem isStrictWeaklyNArySPrimary_of_subset (hST : S ⊆ T) (_hS : IsNAryMultiplicative S)
    (_hT : IsNAryMultiplicative T)
    (hcover : ∀ s ∈ T, ∃ s' ∈ T, hmul (NAry.oneSlot n s' s) ∈ S)
    (hQ : IsStrictWeaklyNArySPrimary Q T) : IsStrictWeaklyNArySPrimary Q S := by
  rcases isStrictWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hsT, hQ'⟩
  obtain ⟨s', _, htS⟩ := hcover s hsT
  have hn : 2 ≤ n := two_le_mul A
  let i₁ : Fin n := ⟨1, by omega⟩
  let u : A := hmul (Function.update (NAry.oneSlot n s' s) i₁ 1)
  have hteq : hmul (NAry.oneSlot n s' s) = mulTwo u s := by
    have hone : NAry.oneSlot n s' s = Function.update (NAry.oneSlot n s' s) i₁ s := by
      ext j
      rcases eq_or_ne j i₁ with rfl | hj
      · simp [i₁]
      · simp [hj]
    conv_lhs => rw [hone, hmul_update, mulTwo_comm]
  refine isStrictWeaklyNArySPrimary_iff.mpr
    ⟨hdisj.mono_right hST, mulTwo u s, hteq ▸ htS, fun a ha0 haQ i ↦ ?_⟩
  rcases hQ' a ha0 haQ i with hQai | hRad
  · exact Or.inl (by rw [mulTwo_assoc]; exact Q.mulTwo_mem u hQai)
  · exact Or.inr (by rw [hmul_update_mulTwo]; exact Q.rad.mulTwo_mem u hRad)

private lemma colon_branch {s : A} (a : Fin n → A) (i : Fin n)
    (hi : a i ∈ Q.colon s ∨ hmul (Function.update a i 1) ∈ (Q.colon s).rad) :
    mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad := by
  rcases hi with hcol | hrad
  · exact Or.inl (by rw [mulTwo_comm]; exact mem_colon_iff.mp hcol)
  · refine Or.inr ?_
    rw [hmul_update]
    obtain ⟨u, hu, hucol⟩ := mem_rad_iff.mp hrad
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [mem_colon_iff] at hucol
    refine mem_rad_iff.mpr ⟨u' + 1, by omega, ?_⟩
    rw [← mulTwo_mpow, mpow_succ s u']
    have heq : mulTwo (mulTwo (mpow s u') s) (mpow (hmul (Function.update a i 1)) (u' + 1)) =
        mulTwo (mpow s u') (mulTwo (mpow (hmul (Function.update a i 1)) (u' + 1)) s) := by
      rw [mulTwo_assoc, mulTwo_comm s]
    rw [heq]
    exact Q.mulTwo_mem (mpow s u') hucol

/-- If `Q` is disjoint from an `n`-ary multiplicative set `S` and `Q.colon s` is weakly `n`-ary
primary for some `s ∈ S`, then `Q` is weakly `n`-ary `S`-primary. -/
theorem isWeaklyNArySPrimary_of_colon (_hS : IsNAryMultiplicative S)
    (hdisj : Disjoint (Q : Set A) S) {s : A} (hs : s ∈ S)
    (hQs : IsWeaklyNAryPrimary (Q.colon s)) : IsWeaklyNArySPrimary Q S := by
  refine isWeaklyNArySPrimary_iff.mpr ⟨hdisj, s, hs, fun a ha0 haQ ↦ ?_⟩
  obtain ⟨i, hi⟩ := (isWeaklyNAryPrimary_iff.mp hQs).2 a ha0 (le_colon Q s haQ)
  exact ⟨i, colon_branch a i hi⟩

/-- If `Q` is disjoint from an `n`-ary multiplicative set `S` and `Q.colon s` is strictly weakly
`n`-ary primary for some `s ∈ S`, then `Q` is strictly weakly `n`-ary `S`-primary. -/
theorem isStrictWeaklyNArySPrimary_of_colon (_hS : IsNAryMultiplicative S)
    (hdisj : Disjoint (Q : Set A) S) {s : A} (hs : s ∈ S)
    (hQs : IsStrictWeaklyNAryPrimary (Q.colon s)) : IsStrictWeaklyNArySPrimary Q S := by
  refine isStrictWeaklyNArySPrimary_iff.mpr ⟨hdisj, s, hs, fun a ha0 haQ i ↦ ?_⟩
  exact colon_branch a i ((isStrictWeaklyNAryPrimary_iff.mp hQs).2 a ha0 (le_colon Q s haQ) i)

end ClosureAndRadical

end Papers.arxiv_2408_01758
