module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Mirza, Nikhil Karamchandani, Niranjan
   Balachandran, "Cascaded Group Testing", arXiv:2405.17917 (v2),
   https://arxiv.org/abs/2405.17917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17917.Characterization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Cascaded Group Testing: Explicit Constructions and Asymptotic Upper Bound

Formalization of Section 6 (`Sec:Exp`, Sections 6.1–6.3, Example 6.1, Equations (6)–(7),
Claim 4 / `Claim:Proc`, Claim 5 / `Claim:Loglog`) and Appendices E–F (`Sec:AppClaim`, `Sec:Loglog`)
of Mirza, Karamchandani, and Balachandran, *Cascaded Group Testing* (`arXiv:2405.17917v2`),
proved under standard Lean axioms.

## Main declarations

- `designK1`, `isFeasible_designK1`, `optimalTests_eq_one`: exact optimal 1-test construction for
  `K = 1` (Section 6.1).
- `designK2`, `isFeasible_designK2`, `optimalTests_eq_two`: exact optimal 2-test construction for
  `K = 2` (Section 6.1).
- `kroneckerPerm`, `precedes_kroneckerPerm_iff`, `outcome_kroneckerPerm_eq_some`: Kronecker block
  composition `s₁ ∘ s₂` on `Fin (n * n)` and its exact block-precedence and outcome
  characterization (Section 6.2).
- `procA3`, `card_procA3_le`, `isFeasible_procA3`, `example_6_1`, `optimalTests_sq_three_le`:
  Procedure `𝒜` for `K = 3`, Example 6.1 (`n = 3, N = 9`), and Equation (6) (Section 6.2).
- `genProcA`, `card_genProcA_le`, `isFeasible_genProcA`, `optimalTests_sq_le`: Generalized
  Procedure `𝒜`, Claim 4 (`Claim:Proc`, Appendix E), and Equation (7) (Section 6.3).
- `logLogExponent` and `optimalTests_isBigO_logLog`: Claim 5 (`Claim:Loglog`, Appendix F),
  establishing `T(N, K) = O((log log N)^{2^{K - 2} - 1})` for every fixed `K ≥ 3`.

## Source correspondence

- Section 6.1 (lines 329–337): `designK1`, `isFeasible_designK1`, `optimalTests_eq_one`,
  `designK2`, `isFeasible_designK2`, `optimalTests_eq_two`.
- Section 6.2 (lines 340–383): `kroneckerPerm`, `procA3`, `card_procA3_le`, `isFeasible_procA3`,
  `example_6_1`, `optimalTests_sq_three_le`.
- Section 6.3 and Appendix E (`Claim:Proc`, `Sec:AppClaim`, lines 401–431, 567–586): `genProcA`,
  `card_genProcA_le`, `isFeasible_genProcA`, `optimalTests_sq_le`.
- Section 6.3 and Appendix F (`Claim:Loglog`, `Sec:Loglog`, lines 433–436, 588–609):
  `logLogExponent`, `optimalTests_isBigO_logLog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17917

/-! ### Section 6.1: Optimal Constructions for `K = 1, 2` -/

/-- The single-test construction `{(0, 1, …, N - 1)}` for `K = 1` (Section 6.1). -/
def designK1 (N : ℕ) : TestingDesign (Fin N) :=
  {CascadedTest.ofFinPerm 1}

theorem designK1_def (N : ℕ) : designK1 N = {CascadedTest.ofFinPerm 1} :=
  rfl

@[simp]
theorem card_designK1 (N : ℕ) : (designK1 N).card = 1 :=
  Finset.card_singleton _

/-- Feasibility of `designK1 N` for `K = 1` (Section 6.1). -/
theorem isFeasible_designK1 (N : ℕ) : (designK1 N).IsFeasible 1 := by
  intro S₁ hS₁ S₂ hS₂ hresp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext x
    exact Fin.elim0 x
  · have hcond : ∀ S : Finset (Fin N), S.card = 1 → ∀ v ∈ S,
        ∃ t ∈ designK1 N, t.outcome S = some v := by
      intro S hS v hv
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hS
      rw [hu] at hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      rw [hu]
      refine ⟨CascadedTest.ofFinPerm 1, Finset.mem_singleton_self _, ?_⟩
      rw [CascadedTest.outcome_eq_some_iff]
      refine ⟨CascadedTest.mem_ofFinPerm 1 v, Finset.mem_singleton_self v, ?_⟩
      intro x _ hx hxne
      simp only [Finset.mem_singleton] at hx
      exact absurd hx hxne
    exact ((designK1 N).isFeasible_iff_forall_card_eq le_rfl
      (by simpa using (by omega : 1 ≤ N))).mpr hcond hS₁ hS₂ hresp

/-- Exact optimal test count `T(N, 1) = 1` for `1 ≤ N` (Section 6.1). -/
theorem optimalTests_eq_one {N : ℕ} (hN : 1 ≤ N) : optimalTests N 1 = 1 := by
  refine Nat.le_antisymm ?_ ?_
  · calc
      optimalTests N 1 ≤ (designK1 N).card := optimalTests_le_card hN (isFeasible_designK1 N)
      _ = 1 := card_designK1 N
  · obtain ⟨𝒯, hfeas, hcard⟩ := exists_isFeasible_card_eq_optimalTests hN
    rw [← hcard]
    by_contra! hzero
    have hemp : 𝒯 = ∅ := Finset.card_eq_zero.mp (by omega)
    let x₀ : Fin N := ⟨0, hN⟩
    have hresp : 𝒯.response ∅ = 𝒯.response {x₀} := by
      funext ⟨t, ht⟩
      rw [hemp] at ht
      simp at ht
    have hEq := hfeas (by simp) (by simp) hresp
    have : x₀ ∈ (∅ : Finset (Fin N)) := hEq ▸ Finset.mem_singleton_self x₀
    simp at this

/-- The two-test construction `{(0, 1, …, N - 1), (N - 1, …, 1, 0)}` for `K = 2` (Section 6.1). -/
def designK2 (N : ℕ) : TestingDesign (Fin N) :=
  {CascadedTest.ofFinPerm 1, CascadedTest.ofFinPerm Fin.revPerm}

theorem designK2_def (N : ℕ) :
    designK2 N = {CascadedTest.ofFinPerm 1, CascadedTest.ofFinPerm Fin.revPerm} :=
  rfl

theorem card_designK2_le (N : ℕ) : (designK2 N).card ≤ 2 :=
  Finset.card_insert_le _ _

private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : ℕ) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: l, hnd, 0, _ => by simp
  | a :: l, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
    have hne : a ≠ l[i]'hi' := fun h ↦ hnd.1 (h ▸ List.getElem_mem hi')
    simp [List.idxOf_cons_ne _ hne, nodup_idxOf_getElem hnd.2 i hi']

private lemma ofFinPerm_items {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (CascadedTest.ofFinPerm σ).items = (List.finRange N).map σ :=
  rfl

private lemma extendToFinPerm_items {N : ℕ} (t : CascadedTest (Fin N)) :
    (CascadedTest.extendToFinPerm t).items =
      t.items ++ (List.finRange N).filter (· ∉ t.items) :=
  rfl

private lemma precedes_ofFinPerm_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : Fin N) :
    (CascadedTest.ofFinPerm σ).Precedes x y ↔ σ.symm x < σ.symm y := by
  rw [CascadedTest.precedes_def]
  simp only [CascadedTest.mem_ofFinPerm, true_and]
  have hlen : (CascadedTest.ofFinPerm σ).items.length = N := by
    simp [ofFinPerm_items]
  have hidx : ∀ z : Fin N, (CascadedTest.ofFinPerm σ).items.idxOf z = (σ.symm z).1 := by
    intro z
    have hlt : (σ.symm z).1 < (CascadedTest.ofFinPerm σ).items.length := by
      rw [hlen]
      exact (σ.symm z).2
    have hget : (CascadedTest.ofFinPerm σ).items[(σ.symm z).1]'hlt = z := by
      simp [ofFinPerm_items]
    calc
      (CascadedTest.ofFinPerm σ).items.idxOf z
          = (CascadedTest.ofFinPerm σ).items.idxOf
              ((CascadedTest.ofFinPerm σ).items[(σ.symm z).1]'hlt) := by rw [hget]
      _ = (σ.symm z).1 := nodup_idxOf_getElem (CascadedTest.ofFinPerm σ).nodup _ hlt
  rw [hidx x, hidx y]
  rfl

/-- Feasibility of `designK2 N` for `K = 2` (Section 6.1). -/
theorem isFeasible_designK2 (N : ℕ) : (designK2 N).IsFeasible 2 := by
  by_cases hN2 : 2 ≤ N
  · rw [(designK2 N).isFeasible_iff_forall_card_eq (by decide) (by simpa using hN2)]
    have hcase : ∀ u w : Fin N, u ≠ w →
        ∃ t ∈ designK2 N, t.outcome {u, w} = some u := by
      intro u w huw
      rcases Nat.lt_trichotomy u.1 w.1 with hlt | heq | hgt
      · refine ⟨CascadedTest.ofFinPerm 1, by simp [designK2], ?_⟩
        rw [CascadedTest.outcome_eq_some_iff]
        refine ⟨CascadedTest.mem_ofFinPerm 1 u, by simp, ?_⟩
        intro x _ hx hxu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl hxu
        · rw [precedes_ofFinPerm_iff]
          exact hlt
      · exact absurd (Fin.ext heq) huw
      · refine ⟨CascadedTest.ofFinPerm Fin.revPerm, by simp [designK2], ?_⟩
        rw [CascadedTest.outcome_eq_some_iff]
        refine ⟨CascadedTest.mem_ofFinPerm Fin.revPerm u, by simp, ?_⟩
        intro x _ hx hxu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl hxu
        · rw [precedes_ofFinPerm_iff]
          simpa [Fin.revPerm, Fin.rev_lt_rev] using hgt
    intro S hS v hv
    obtain ⟨a, b, hab, hS_eq⟩ := Finset.card_eq_two.mp hS
    rw [hS_eq] at hv ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hva | hvb
    · rw [hva]; exact hcase a b hab
    · rw [hvb, Finset.pair_comm]; exact hcase b a hab.symm
  · have hsub : designK1 N ⊆ designK2 N := by
      intro t ht
      simp only [designK1, Finset.mem_singleton] at ht
      simp [designK2, ht]
    intro S₁ hS₁ S₂ hS₂ hresp
    have hS₁' : S₁.card ≤ 1 := by
      have : S₁.card ≤ N := by simpa using S₁.card_le_univ
      omega
    have hS₂' : S₂.card ≤ 1 := by
      have : S₂.card ≤ N := by simpa using S₂.card_le_univ
      omega
    refine isFeasible_designK1 N hS₁' hS₂' ?_
    funext ⟨t, ht⟩
    exact congr_fun hresp ⟨t, hsub ht⟩

/-- General lower bound `K ≤ T(N, K)` for `1 ≤ K ≤ N` via disjoint first-item fibers. -/
theorem le_optimalTests {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) : K ≤ optimalTests N K := by
  obtain ⟨𝒯, hfeas, hcard⟩ := exists_isFeasible_card_eq_optimalTests hKN
  rw [← hcard]
  let S : Finset (Fin N) := (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb hKN)
  have hScard : S.card = K := by simp [S]
  have hfc := (𝒯.isFeasible_iff_one_le_firstCount hK1 (by simpa using hKN)).mp hfeas S hScard
  calc
    K = ∑ _v ∈ S, 1 := by simp [hScard]
    _ ≤ ∑ v ∈ S, 𝒯.firstCount S v := Finset.sum_le_sum fun v hv ↦ hfc v hv
    _ ≤ 𝒯.card := 𝒯.sum_firstCount_le S

/-- Exact optimal test count `T(N, 2) = 2` for `2 ≤ N` (Section 6.1). -/
theorem optimalTests_eq_two {N : ℕ} (hN : 2 ≤ N) : optimalTests N 2 = 2 :=
  Nat.le_antisymm
    (le_trans (optimalTests_le_card hN (isFeasible_designK2 N)) (card_designK2_le N))
    (le_optimalTests (by decide) hN)

/-! ### Section 6.2–6.3: Kronecker Block Composition and Procedure `𝒜` -/

/-- Kronecker block composition `s₁ ∘ s₂` of two permutations on `Fin n`, arranging block `A_i`
according to `s₂` and the `n` blocks `A_0, …, A_{n - 1}` according to `s₁` (Section 6.2). -/
def kroneckerPerm {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n * n)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr s₁ s₂).trans finProdFinEquiv)

theorem kroneckerPerm_def {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n)) :
    kroneckerPerm s₁ s₂ =
      finProdFinEquiv.symm.trans ((Equiv.prodCongr s₁ s₂).trans finProdFinEquiv) :=
  rfl

@[simp]
theorem kroneckerPerm_apply {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n)) (i j : Fin n) :
    kroneckerPerm s₁ s₂ (finProdFinEquiv (i, j)) = finProdFinEquiv (s₁ i, s₂ j) := by
  simp [kroneckerPerm]

@[simp]
theorem kroneckerPerm_symm_apply {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (kroneckerPerm s₁ s₂).symm (finProdFinEquiv (i, j)) =
      finProdFinEquiv (s₁.symm i, s₂.symm j) := by
  simp [kroneckerPerm]

private lemma finProdFinEquiv_lt_iff {m n : ℕ} (p q : Fin m × Fin n) :
    finProdFinEquiv p < finProdFinEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  have hp : (finProdFinEquiv p).1 = p.2.1 + n * p.1.1 := by
    simp [finProdFinEquiv]
  have hq : (finProdFinEquiv q).1 = q.2.1 + n * q.1.1 := by
    simp [finProdFinEquiv]
  rw [Fin.lt_def, hp, hq]
  have hp2 : p.2.1 < n := p.2.2
  have hq2 : q.2.1 < n := q.2.2
  rcases Nat.lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
  · have h1 : p.1 < q.1 := hlt
    have hmul : n * p.1.1 + n ≤ n * q.1.1 := by
      calc
        n * p.1.1 + n = n * (p.1.1 + 1) := by ring
        _ ≤ n * q.1.1 := Nat.mul_le_mul_left n hlt
    exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by omega⟩
  · have heq' : p.1 = q.1 := Fin.ext heq
    rw [heq, heq']
    simp only [Fin.lt_def, lt_self_iff_false, true_and, false_or]
    omega
  · have hnot1 : ¬ p.1 < q.1 := Nat.not_lt_of_gt hgt
    have hnot2 : p.1 ≠ q.1 := fun h ↦ Nat.ne_of_gt hgt (congrArg Fin.val h)
    have hmul : n * q.1.1 + n ≤ n * p.1.1 := by
      calc
        n * q.1.1 + n = n * (q.1.1 + 1) := by ring
        _ ≤ n * p.1.1 := Nat.mul_le_mul_left n hgt
    exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> contradiction⟩

/-- Exact precedence characterization for `kroneckerPerm s₁ s₂` (Section 6.2). -/
theorem precedes_kroneckerPerm_iff {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n))
    (i₁ j₁ i₂ j₂ : Fin n) :
    (CascadedTest.ofFinPerm (kroneckerPerm s₁ s₂)).Precedes
        (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) ↔
      (CascadedTest.ofFinPerm s₁).Precedes i₁ i₂ ∨
        (i₁ = i₂ ∧ (CascadedTest.ofFinPerm s₂).Precedes j₁ j₂) := by
  rw [precedes_ofFinPerm_iff, kroneckerPerm_symm_apply, kroneckerPerm_symm_apply,
    finProdFinEquiv_lt_iff, precedes_ofFinPerm_iff, precedes_ofFinPerm_iff,
    Equiv.injective s₁.symm |>.eq_iff]

/-- The set of block indices `i : Fin n` containing at least one item of
`S : Finset (Fin (n * n))`. -/
def activeBlocks {n : ℕ} (S : Finset (Fin (n * n))) : Finset (Fin n) :=
  S.image fun x ↦ (finProdFinEquiv.symm x).1

/-- The within-block slice `{j : Fin n | finProdFinEquiv (i, j) ∈ S}` of block `i`. -/
def blockSlice {n : ℕ} (i : Fin n) (S : Finset (Fin (n * n))) : Finset (Fin n) :=
  (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = i).image fun x ↦ (finProdFinEquiv.symm x).2

/-- Unified block-outcome lemma for `kroneckerPerm s₁ s₂`: if `i` is the first active block of `S`
under `s₁` and `j` is the first item of `S` in block `i` under `s₂`, then `kroneckerPerm s₁ s₂`
outputs `finProdFinEquiv (i, j)` on `S`. -/
theorem outcome_kroneckerPerm_eq_some {n : ℕ} (s₁ s₂ : Equiv.Perm (Fin n))
    (S : Finset (Fin (n * n))) (i j : Fin n)
    (h₁ : (CascadedTest.ofFinPerm s₁).outcome (activeBlocks S) = some i)
    (h₂ : (CascadedTest.ofFinPerm s₂).outcome (blockSlice i S) = some j) :
    (CascadedTest.ofFinPerm (kroneckerPerm s₁ s₂)).outcome S =
      some (finProdFinEquiv (i, j)) := by
  have hj_mem := (CascadedTest.mem_of_outcome_eq_some h₂).2
  simp only [blockSlice, Finset.mem_image, Finset.mem_filter] at hj_mem
  obtain ⟨v, ⟨hvS, hvi⟩, hvj⟩ := hj_mem
  have hv_eq : v = finProdFinEquiv (i, j) := by
    apply finProdFinEquiv.symm.injective
    rw [finProdFinEquiv.symm_apply_apply]
    exact Prod.ext hvi hvj
  rw [← hv_eq, CascadedTest.outcome_eq_some_iff]
  refine ⟨CascadedTest.mem_ofFinPerm _ v, hvS, ?_⟩
  intro x _ hxS hxv
  let p := finProdFinEquiv.symm x
  have hx_eq : x = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply x).symm
  have hp1_act : p.1 ∈ activeBlocks S :=
    Finset.mem_image.mpr ⟨x, hxS, rfl⟩
  rw [hv_eq, hx_eq, precedes_kroneckerPerm_iff]
  by_cases hpi : i = p.1
  · right
    refine ⟨hpi, ?_⟩
    have hp2_slice : p.2 ∈ blockSlice i S := by
      simp only [blockSlice, Finset.mem_image, Finset.mem_filter]
      exact ⟨x, ⟨hxS, hpi.symm⟩, rfl⟩
    have hp2_ne : p.2 ≠ j := by
      intro hp2j
      apply hxv
      rw [hx_eq, hv_eq]
      exact congrArg finProdFinEquiv (Prod.ext hpi.symm hp2j)
    exact ((CascadedTest.outcome_eq_some_iff _ _ _).mp h₂).2.2 p.2
      (CascadedTest.mem_ofFinPerm _ p.2) hp2_slice hp2_ne
  · left
    exact ((CascadedTest.outcome_eq_some_iff _ _ _).mp h₁).2.2 p.1
      (CascadedTest.mem_ofFinPerm _ p.1) hp1_act (Ne.symm hpi)

/-- Convert a cascaded test `t` on `Fin n` to a full-universe permutation via `extendToFinPerm`. -/
def CascadedTest.toFinPerm {n : ℕ} (t : CascadedTest (Fin n)) : Equiv.Perm (Fin n) where
  toFun k := t.extendToFinPerm.items[k.1]'(by
    rw [← CascadedTest.length_def, CascadedTest.extendToFinPerm_length]
    exact k.2)
  invFun x := ⟨t.extendToFinPerm.items.idxOf x, by
    have hlt := List.idxOf_lt_length_of_mem (CascadedTest.mem_extendToFinPerm t x)
    rwa [← CascadedTest.length_def, CascadedTest.extendToFinPerm_length] at hlt⟩
  left_inv k := by
    ext
    exact nodup_idxOf_getElem t.extendToFinPerm.nodup k.1 (by
      rw [← CascadedTest.length_def, CascadedTest.extendToFinPerm_length]
      exact k.2)
  right_inv x :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (CascadedTest.mem_extendToFinPerm t x))

@[simp]
theorem ofFinPerm_toFinPerm {n : ℕ} (t : CascadedTest (Fin n)) :
    CascadedTest.ofFinPerm t.toFinPerm = t.extendToFinPerm := by
  ext1
  apply List.ext_getElem
  · simp [ofFinPerm_items, ← CascadedTest.length_def, CascadedTest.extendToFinPerm_length]
  · intro i hi₁ hi₂
    simp [ofFinPerm_items, CascadedTest.toFinPerm]

@[simp]
theorem toFinPerm_ofFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (CascadedTest.ofFinPerm σ).toFinPerm = σ := by
  ext k
  have hext : (CascadedTest.ofFinPerm σ).extendToFinPerm = CascadedTest.ofFinPerm σ := by
    ext1
    simp only [extendToFinPerm_items, ofFinPerm_items, List.append_right_eq_self,
      List.filter_eq_nil_iff, List.mem_finRange, List.mem_map, true_and, forall_true_left]
    exact fun a h ↦ decide_eq_true_iff.mp h ⟨σ.symm a, σ.apply_symm_apply a⟩
  have hitems : (CascadedTest.ofFinPerm σ).extendToFinPerm.items =
      (CascadedTest.ofFinPerm σ).items := congrArg CascadedTest.items hext
  have hitem : (CascadedTest.ofFinPerm σ).extendToFinPerm.items[k.1]'(by
      rw [← CascadedTest.length_def, CascadedTest.extendToFinPerm_length]
      exact k.2) =
      (CascadedTest.ofFinPerm σ).items[k.1]'(by simp [ofFinPerm_items]) :=
    List.getElem_of_eq hitems _
  change ((CascadedTest.ofFinPerm σ).extendToFinPerm.items[k.1]'(by
    rw [← CascadedTest.length_def, CascadedTest.extendToFinPerm_length]
    exact k.2)).1 = (σ k).1
  rw [hitem]
  simp [ofFinPerm_items]

/-- Generalized Procedure `𝒜` (`Sec:Exp`, Section 6.3): from a `(n, K)`-feasible design `𝒯₁` and
a `(n, K - 1)`-feasible design `𝒢₁`, builds `ℱ ∪ ℋ` on `Fin (n * n)` where
`ℱ = {t ∘ t : t ∈ 𝒯₁}` and `ℋ = {g ∘ g' : g, g' ∈ 𝒢₁}`. -/
def genProcA {n : ℕ} (𝒯₁ 𝒢₁ : TestingDesign (Fin n)) : TestingDesign (Fin (n * n)) :=
  (𝒯₁.image fun t ↦ CascadedTest.ofFinPerm (kroneckerPerm t.toFinPerm t.toFinPerm)) ∪
    ((𝒢₁ ×ˢ 𝒢₁).image fun p ↦
      CascadedTest.ofFinPerm (kroneckerPerm p.1.toFinPerm p.2.toFinPerm))

theorem card_genProcA_le {n : ℕ} (𝒯₁ 𝒢₁ : TestingDesign (Fin n)) :
    (genProcA 𝒯₁ 𝒢₁).card ≤ 𝒯₁.card + 𝒢₁.card ^ 2 := by
  dsimp [genProcA]
  calc
    _ ≤ (𝒯₁.image fun t ↦
          CascadedTest.ofFinPerm (kroneckerPerm t.toFinPerm t.toFinPerm)).card +
        ((𝒢₁ ×ˢ 𝒢₁).image fun p ↦
          CascadedTest.ofFinPerm (kroneckerPerm p.1.toFinPerm p.2.toFinPerm)).card :=
      Finset.card_union_le _ _
    _ ≤ 𝒯₁.card + (𝒢₁ ×ˢ 𝒢₁).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 𝒯₁.card + 𝒢₁.card ^ 2 := by
      rw [Finset.card_product, sq]

private lemma outcome_ofFinPerm_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (CascadedTest.ofFinPerm σ).outcome {x} = some x := by
  rw [CascadedTest.outcome_eq_some_iff]
  refine ⟨CascadedTest.mem_ofFinPerm σ x, Finset.mem_singleton_self x, ?_⟩
  intro y _ hy hyx
  simp only [Finset.mem_singleton] at hy
  exact absurd hy hyx

private lemma exists_superset_card_fin {n K : ℕ} {A : Finset (Fin n)}
    (hA : A.card ≤ K) (hKn : K ≤ n) :
    ∃ B : Finset (Fin n), A ⊆ B ∧ B.card = K := by
  induction K with
  | zero => exact ⟨A, subset_rfl, Nat.eq_zero_of_le_zero hA⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hA with hcard | hlt
    · exact ⟨A, subset_rfl, hcard⟩
    · obtain ⟨B, hAB, hBcard⟩ := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hKn)
      have hB_lt : B.card < (Finset.univ : Finset (Fin n)).card := by
        simpa [hBcard] using hKn
      have hne : (Finset.univ \ B).Nonempty := Finset.sdiff_nonempty.mpr fun huniv ↦
        Nat.not_lt_of_le (Finset.card_le_card huniv) hB_lt
      obtain ⟨x, hx⟩ := hne
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      exact ⟨insert x B, Finset.Subset.trans hAB (Finset.subset_insert x B), by
        rw [Finset.card_insert_of_notMem hxB, hBcard]⟩

private lemma exists_outcome_of_le_card {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {𝒟 : TestingDesign (Fin n)} (hfeas : 𝒟.IsFeasible K)
    {A : Finset (Fin n)} (hA : A.card ≤ K) {u : Fin n} (hu : u ∈ A) :
    ∃ t ∈ 𝒟, (CascadedTest.ofFinPerm t.toFinPerm).outcome A = some u := by
  obtain ⟨B, hAB, hBcard⟩ := exists_superset_card_fin hA hKn
  obtain ⟨t, ht, hout⟩ :=
    (𝒟.isFeasible_iff_forall_card_eq hK1 (by simpa using hKn)).mp hfeas B hBcard u (hAB hu)
  refine ⟨t, ht, ?_⟩
  rw [ofFinPerm_toFinPerm]
  exact CascadedTest.outcome_eq_some_of_subset hAB
    (CascadedTest.outcome_extendToFinPerm_eq_some hout) hu

/-- **Claim 4 (`Claim:Proc`, Appendix E `Sec:AppClaim`)**: For `3 ≤ K ≤ n`, if `𝒯₁` is
`(Fin n, K)`-feasible and `𝒢₁` is `(Fin n, K - 1)`-feasible, then `genProcA 𝒯₁ 𝒢₁` is
`(Fin (n * n), K)`-feasible. -/
theorem isFeasible_genProcA {n K : ℕ} (hK : 3 ≤ K) (hKn : K ≤ n)
    {𝒯₁ 𝒢₁ : TestingDesign (Fin n)} (h𝒯 : 𝒯₁.IsFeasible K) (h𝒢 : 𝒢₁.IsFeasible (K - 1)) :
    (genProcA 𝒯₁ 𝒢₁).IsFeasible K := by
  have hKn2 : K ≤ Fintype.card (Fin (n * n)) := by
    simp only [Fintype.card_fin]
    exact le_trans hKn (Nat.le_mul_self n)
  rw [(genProcA 𝒯₁ 𝒢₁).isFeasible_iff_forall_card_eq (by omega) hKn2]
  intro S hS v hv
  let p := finProdFinEquiv.symm v
  have hv_eq : v = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply v).symm
  have hp1_mem : p.1 ∈ activeBlocks S := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hp2_mem : p.2 ∈ blockSlice p.1 S := by
    simp only [blockSlice, Finset.mem_image, Finset.mem_filter]
    exact ⟨v, ⟨hv, rfl⟩, rfl⟩
  have hact_le : (activeBlocks S).card ≤ K := hS ▸ Finset.card_image_le
  have hact_pos : 1 ≤ (activeBlocks S).card := Finset.card_pos.mpr ⟨p.1, hp1_mem⟩
  rcases Nat.eq_or_lt_of_le hact_pos with hact1 | hact_gt1
  · -- Case 1: all K items fall in a single block A_{p.1}
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hact1.symm
    have hact_eq : activeBlocks S = {p.1} := by
      rw [hi₀] at hp1_mem ⊢
      simp only [Finset.mem_singleton] at hp1_mem
      rw [hp1_mem]
    have hfilt_eq : (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1) = S := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      have hmem : (finProdFinEquiv.symm x).1 ∈ activeBlocks S :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [hact_eq, Finset.mem_singleton] at hmem
      exact hmem
    have hslice_card : (blockSlice p.1 S).card = K := by
      dsimp [blockSlice]
      rw [hfilt_eq]
      refine (Finset.card_bij
        (s := S) (t := S.image fun x : Fin (n * n) ↦ (finProdFinEquiv.symm x).2)
        (fun x _ ↦ (finProdFinEquiv.symm x).2)
        (fun x hx ↦ Finset.mem_image_of_mem _ hx) ?_
        (fun y hy ↦ by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
          exact ⟨x, hx, hxy⟩)).symm.trans hS
      intro x hx y hy hxy
      have hx1 : (finProdFinEquiv.symm x).1 = p.1 := by
        have h : (finProdFinEquiv.symm x).1 ∈ activeBlocks S :=
          Finset.mem_image.mpr ⟨x, hx, rfl⟩
        rwa [hact_eq, Finset.mem_singleton] at h
      have hy1 : (finProdFinEquiv.symm y).1 = p.1 := by
        have h : (finProdFinEquiv.symm y).1 ∈ activeBlocks S :=
          Finset.mem_image.mpr ⟨y, hy, rfl⟩
        rwa [hact_eq, Finset.mem_singleton] at h
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (α := Fin n) (β := Fin n) (hx1.trans hy1.symm) hxy
    obtain ⟨t, ht, hout2⟩ :=
      exists_outcome_of_le_card (by omega) hKn h𝒯 (le_of_eq hslice_card) hp2_mem
    refine ⟨CascadedTest.ofFinPerm (kroneckerPerm t.toFinPerm t.toFinPerm),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
    rw [hv_eq]
    refine outcome_kroneckerPerm_eq_some t.toFinPerm t.toFinPerm S p.1 p.2 ?_ hout2
    rw [hact_eq]
    exact outcome_ofFinPerm_singleton t.toFinPerm p.1
  · rcases Nat.eq_or_lt_of_le hact_le with hactK | hact_ltK
    · -- Case 2: all K items fall in K distinct blocks
      have hslice_card : (blockSlice p.1 S).card = 1 := by
        by_contra! hne1
        have hslice_ge2 : 2 ≤ (blockSlice p.1 S).card := by
          have hpos : 1 ≤ (blockSlice p.1 S).card := Finset.card_pos.mpr ⟨p.2, hp2_mem⟩
          omega
        have hfib_p1 : 2 ≤ (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1).card :=
          le_trans hslice_ge2 Finset.card_image_le
        have hpart : S = (activeBlocks S).biUnion
            fun i ↦ S.filter fun x ↦ (finProdFinEquiv.symm x).1 = i := by
          ext x
          simp only [activeBlocks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
        have hdisj : ((activeBlocks S : Set (Fin n))).PairwiseDisjoint
            fun i ↦ S.filter fun x ↦ (finProdFinEquiv.symm x).1 = i := by
          intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x h₁ h₂
          simp only [Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)
        have hsum_card : S.card = ∑ i ∈ activeBlocks S,
            (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = i).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_biUnion hdisj
        have hother : ∑ i ∈ (activeBlocks S).erase p.1, 1 ≤
            ∑ i ∈ (activeBlocks S).erase p.1,
              (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = i).card := by
          apply Finset.sum_le_sum
          intro i hi
          have hi_act : i ∈ activeBlocks S := (Finset.mem_erase.mp hi).2
          obtain ⟨x, hxS, hxi⟩ := Finset.mem_image.mp hi_act
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩
        rw [← Finset.add_sum_erase _ _ hp1_mem] at hsum_card
        have herase_card : ((activeBlocks S).erase p.1).card = K - 1 := by
          rw [Finset.card_erase_of_mem hp1_mem, hactK]
        simp only [Finset.sum_const, herase_card, smul_eq_mul, mul_one] at hother
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hslice_card
      have hslice_eq : blockSlice p.1 S = {p.2} := by
        rw [hj₀] at hp2_mem ⊢
        simp only [Finset.mem_singleton] at hp2_mem
        rw [hp2_mem]
      obtain ⟨t, ht, hout1⟩ :=
        exists_outcome_of_le_card (by omega) hKn h𝒯 (le_of_eq hactK) hp1_mem
      refine ⟨CascadedTest.ofFinPerm (kroneckerPerm t.toFinPerm t.toFinPerm),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
      rw [hv_eq]
      refine outcome_kroneckerPerm_eq_some t.toFinPerm t.toFinPerm S p.1 p.2 hout1 ?_
      rw [hslice_eq]
      exact outcome_ofFinPerm_singleton t.toFinPerm p.2
    · -- Case 3: 1 < |activeBlocks S| < K, so activeBlocks S and blockSlice p.1 S have size ≤ K - 1
      have hact_le_Km1 : (activeBlocks S).card ≤ K - 1 := by omega
      obtain ⟨i', hi'_act, hi'_ne⟩ :=
        Finset.exists_mem_ne (show 1 < (activeBlocks S).card by omega) p.1
      obtain ⟨x', hx'S, hx'i⟩ := Finset.mem_image.mp hi'_act
      have hx'_notMem : x' ∉ S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1 := by
        simp only [Finset.mem_filter]
        exact fun ⟨_, h⟩ ↦ hi'_ne (hx'i.symm.trans h)
      have hfilt_sub : (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ hx'_notMem ?_⟩
        rw [← heq] at hx'S
        exact hx'S
      have hslice_le_Km1 : (blockSlice p.1 S).card ≤ K - 1 := by
        have hlt : (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1).card < S.card :=
          Finset.card_lt_card hfilt_sub
        have hle1 : (blockSlice p.1 S).card ≤
            (S.filter fun x ↦ (finProdFinEquiv.symm x).1 = p.1).card := Finset.card_image_le
        omega
      obtain ⟨g₁, hg₁, hout1⟩ :=
        exists_outcome_of_le_card (by omega) (by omega) h𝒢 hact_le_Km1 hp1_mem
      obtain ⟨g₂, hg₂, hout2⟩ :=
        exists_outcome_of_le_card (by omega) (by omega) h𝒢 hslice_le_Km1 hp2_mem
      refine ⟨CascadedTest.ofFinPerm (kroneckerPerm g₁.toFinPerm g₂.toFinPerm),
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, rfl⟩), ?_⟩
      rw [hv_eq]
      exact outcome_kroneckerPerm_eq_some g₁.toFinPerm g₂.toFinPerm S p.1 p.2 hout1 hout2

/-- **Equation (7) (`recursion`, Section 6.3)**: For `3 ≤ K ≤ n`,
`T(n^2, K) ≤ T(n, K) + T(n, K - 1)^2`. -/
theorem optimalTests_sq_le {n K : ℕ} (hK : 3 ≤ K) (hKn : K ≤ n) :
    optimalTests (n * n) K ≤ optimalTests n K + optimalTests n (K - 1) ^ 2 := by
  obtain ⟨𝒯₁, h𝒯, hcard𝒯⟩ := exists_isFeasible_card_eq_optimalTests hKn
  obtain ⟨𝒢₁, h𝒢, hcard𝒢⟩ := exists_isFeasible_card_eq_optimalTests (show K - 1 ≤ n by omega)
  have hKn2 : K ≤ n * n := le_trans hKn (Nat.le_mul_self n)
  calc
    optimalTests (n * n) K ≤ (genProcA 𝒯₁ 𝒢₁).card :=
      optimalTests_le_card hKn2 (isFeasible_genProcA hK hKn h𝒯 h𝒢)
    _ ≤ 𝒯₁.card + 𝒢₁.card ^ 2 := card_genProcA_le 𝒯₁ 𝒢₁
    _ = optimalTests n K + optimalTests n (K - 1) ^ 2 := by rw [hcard𝒯, hcard𝒢]

/-- Procedure `𝒜` for `K = 3` (Section 6.2), specializing `genProcA` with `𝒢₁ = designK2 n`. -/
def procA3 {n : ℕ} (𝒯₁ : TestingDesign (Fin n)) : TestingDesign (Fin (n * n)) :=
  genProcA 𝒯₁ (designK2 n)

theorem card_procA3_le {n : ℕ} (𝒯₁ : TestingDesign (Fin n)) :
    (procA3 𝒯₁).card ≤ 𝒯₁.card + 4 := by
  calc
    (procA3 𝒯₁).card ≤ 𝒯₁.card + (designK2 n).card ^ 2 := card_genProcA_le 𝒯₁ (designK2 n)
    _ ≤ 𝒯₁.card + 2 ^ 2 := Nat.add_le_add_left (Nat.pow_le_pow_left (card_designK2_le n) 2) _
    _ = 𝒯₁.card + 4 := rfl

theorem isFeasible_procA3 {n : ℕ} (hn : 3 ≤ n) {𝒯₁ : TestingDesign (Fin n)}
    (h𝒯 : 𝒯₁.IsFeasible 3) : (procA3 𝒯₁).IsFeasible 3 :=
  isFeasible_genProcA le_rfl hn h𝒯 (isFeasible_designK2 n)

/-- **Equation (6) (`Eqn:recursion`, Section 6.2)**: For `3 ≤ n`, `T(n^2, 3) ≤ T(n, 3) + 4`. -/
theorem optimalTests_sq_three_le {n : ℕ} (hn : 3 ≤ n) :
    optimalTests (n * n) 3 ≤ optimalTests n 3 + 4 := by
  obtain ⟨𝒯₁, h𝒯, hcard𝒯⟩ := exists_isFeasible_card_eq_optimalTests hn
  calc
    optimalTests (n * n) 3 ≤ (procA3 𝒯₁).card :=
      optimalTests_le_card (le_trans hn (Nat.le_mul_self n)) (isFeasible_procA3 hn h𝒯)
    _ ≤ 𝒯₁.card + 4 := card_procA3_le 𝒯₁
    _ = optimalTests n 3 + 4 := by rw [hcard𝒯]

private lemma ofFinPerm_kroneckerPerm_fin3_eq (s₁ s₂ : Equiv.Perm (Fin 3))
    (t : CascadedTest (Fin 9)) (hlen : t.items.length = 9)
    (ht : ∀ i j : Fin 3, (s₂ j).1 + 3 * (s₁ i).1 =
      (t.items[j.1 + 3 * i.1]'(by omega)).1) :
    CascadedTest.ofFinPerm (kroneckerPerm s₁ s₂) = t := by
  ext1
  apply List.ext_getElem
  · simp [ofFinPerm_items, hlen]
  · intro idx h₁ h₂
    let k : Fin (3 * 3) := ⟨idx, by omega⟩
    let p := finProdFinEquiv.symm k
    have hk : k = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply k).symm
    have hidx : idx = p.2.1 + 3 * p.1.1 := by
      have h := congrArg Fin.val hk
      simpa [k, finProdFinEquiv] using h
    simp only [ofFinPerm_items, List.getElem_map, List.getElem_finRange]
    apply Fin.ext
    change (kroneckerPerm s₁ s₂ k).1 = (t.items[idx]'h₂).1
    rw [hk, kroneckerPerm_apply]
    have hgoal := ht p.1 p.2
    simpa [p, hidx, finProdFinEquiv] using hgoal

/-- **Example 6.1 (Section 6.2)**: Starting from `𝒯₁ = {(0, 1, 2), (1, 0, 2), (2, 1, 0)}` on
`Fin 3`, Procedure `𝒜` yields a `(Fin 9, 3)`-feasible testing design of size `5`. -/
theorem example_6_1 :
    let 𝒯₁ : TestingDesign (Fin 3) :=
      {CascadedTest.ofFinPerm 1, CascadedTest.ofFinPerm (Equiv.swap 0 1),
        CascadedTest.ofFinPerm Fin.revPerm}
    (procA3 𝒯₁).IsFeasible 3 ∧ (procA3 𝒯₁).card = 5 := by
  intro 𝒯₁
  have h𝒯₁ : 𝒯₁.IsFeasible 3 := by
    rw [TestingDesign.isFeasible_iff_forall_card_eq _ (by decide) (by decide)]
    have hpow : ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)),
        ∀ v ∈ S, ∃ t ∈ 𝒯₁, t.outcome S = some v := by
      decide
    intro S hS v hv
    exact hpow S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) v hv
  let t₁ : CascadedTest (Fin 9) := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8], by decide⟩
  let t₂ : CascadedTest (Fin 9) := ⟨[8, 7, 6, 5, 4, 3, 2, 1, 0], by decide⟩
  let t₃ : CascadedTest (Fin 9) := ⟨[2, 1, 0, 5, 4, 3, 8, 7, 6], by decide⟩
  let t₄ : CascadedTest (Fin 9) := ⟨[6, 7, 8, 3, 4, 5, 0, 1, 2], by decide⟩
  let t₅ : CascadedTest (Fin 9) := ⟨[4, 3, 5, 1, 0, 2, 7, 6, 8], by decide⟩
  let 𝒯₂ : TestingDesign (Fin 9) := {t₁, t₂, t₃, t₄, t₅}
  have h11 : CascadedTest.ofFinPerm (kroneckerPerm (1 : Equiv.Perm (Fin 3)) 1) = t₁ :=
    ofFinPerm_kroneckerPerm_fin3_eq _ _ _ rfl (by decide)
  have hrr : CascadedTest.ofFinPerm (kroneckerPerm (Fin.revPerm (n := 3)) Fin.revPerm) = t₂ :=
    ofFinPerm_kroneckerPerm_fin3_eq _ _ _ rfl (by decide)
  have h1r : CascadedTest.ofFinPerm (kroneckerPerm (1 : Equiv.Perm (Fin 3)) Fin.revPerm) = t₃ :=
    ofFinPerm_kroneckerPerm_fin3_eq _ _ _ rfl (by decide)
  have hr1 : CascadedTest.ofFinPerm (kroneckerPerm (Fin.revPerm (n := 3)) 1) = t₄ :=
    ofFinPerm_kroneckerPerm_fin3_eq _ _ _ rfl (by decide)
  have hss : CascadedTest.ofFinPerm
      (kroneckerPerm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 1)) = t₅ :=
    ofFinPerm_kroneckerPerm_fin3_eq _ _ _ rfl (by decide)
  have heq : procA3 𝒯₁ = 𝒯₂ := by
    ext t
    simp only [procA3, genProcA, designK2, 𝒯₁, 𝒯₂, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, rfl⟩)
      · rcases hs with rfl | rfl | rfl <;> simp only [toFinPerm_ofFinPerm]
        · exact Or.inl h11
        · exact Or.inr (Or.inr (Or.inr (Or.inr hss)))
        · exact Or.inr (Or.inl hrr)
      · rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;>
          simp only [toFinPerm_ofFinPerm]
        · exact Or.inl h11
        · exact Or.inr (Or.inr (Or.inl h1r))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
        · exact Or.inr (Or.inl hrr)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · left; exact ⟨CascadedTest.ofFinPerm 1, Or.inl rfl, h11⟩
      · left; exact ⟨CascadedTest.ofFinPerm Fin.revPerm, Or.inr (Or.inr rfl), hrr⟩
      · right
        exact ⟨(CascadedTest.ofFinPerm 1, CascadedTest.ofFinPerm Fin.revPerm),
          ⟨Or.inl rfl, Or.inr rfl⟩, h1r⟩
      · right
        exact ⟨(CascadedTest.ofFinPerm Fin.revPerm, CascadedTest.ofFinPerm 1),
          ⟨Or.inr rfl, Or.inl rfl⟩, hr1⟩
      · left; exact ⟨CascadedTest.ofFinPerm (Equiv.swap 0 1), Or.inr (Or.inl rfl), hss⟩
  refine ⟨isFeasible_procA3 (n := 3) le_rfl (𝒯₁ := 𝒯₁) h𝒯₁, ?_⟩
  rw [heq]
  decide

/-! ### Section 6.3 and Appendix F: Asymptotic Upper Bound `T(N, K) = O((log log N)^{2^{K-2}-1})` -/

/-- The doubly-logarithmic exponent `a_K = 2^{K - 2} - 1` from Claim 5 (`Claim:Loglog`). -/
def logLogExponent (K : ℕ) : ℕ :=
  2 ^ (K - 2) - 1

theorem logLogExponent_def (K : ℕ) : logLogExponent K = 2 ^ (K - 2) - 1 :=
  rfl

private def tower (b r : ℕ) : ℕ :=
  b ^ (2 ^ r)

private lemma tower_zero (b : ℕ) : tower b 0 = b := by
  simp [tower]

private lemma tower_succ (b r : ℕ) : tower b (r + 1) = tower b r * tower b r := by
  dsimp [tower]
  rw [pow_succ, pow_mul, sq]

private lemma le_tower {b : ℕ} (_hb : 1 ≤ b) (r : ℕ) : b ≤ tower b r := by
  dsimp [tower]
  exact Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos r)) b

private lemma tower_mono {b l r : ℕ} (hb : 0 < b) (hlr : l ≤ r) :
    tower b l ≤ tower b r := by
  dsimp [tower]
  exact Nat.pow_le_pow_right hb (Nat.pow_le_pow_right (by decide) hlr)

private lemma log_gt_one_of_three_le {b : ℕ} (hb : 3 ≤ b) : 1 < Real.log (b : ℝ) := by
  have hexp : Real.exp 1 < (b : ℝ) := by
    have hb' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith [Real.exp_one_lt_d9]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (b : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma tower_ceil_bounds {b N : ℕ} (hb : 3 ≤ b) (hN : b ^ 3 ≤ N) :
    let r := Nat.ceil (Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)))
    N ≤ tower b r ∧ tower b r ≤ N ^ 2 ∧
      (r : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (Real.log (N : ℝ)) := by
  dsimp only
  set r := Nat.ceil (Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)))
  have hb_real : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_gt_one : (1 : ℝ) < (b : ℝ) := by linarith
  have hlogb_gt_one : 1 < Real.log (b : ℝ) := log_gt_one_of_three_le hb
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have hb3_pos : 0 < b ^ 3 := Nat.pow_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hb3_pos hN)
  have hlogbN_ge_three : 3 ≤ Real.logb (b : ℝ) (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le hb_gt_one hN_pos]
    norm_cast
  have hlogbN_pos : 0 < Real.logb (b : ℝ) (N : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglog_pos : 0 < Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hloglog_pos).ne'
  have hN_le_tower : N ≤ tower b r := by
    have hle1 : Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
    have hle2 : Real.logb (b : ℝ) (N : ℝ) ≤ (2 : ℝ) ^ (r : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hlogbN_pos).mp hle1
    rw [Real.rpow_natCast] at hle2
    have hle3 : (N : ℝ) ≤ (b : ℝ) ^ ((2 ^ r : ℕ) : ℝ) :=
      (Real.logb_le_iff_le_rpow hb_gt_one hN_pos).mp (by exact_mod_cast hle2)
    rw [Real.rpow_natCast] at hle3
    have hle3' : ((N : ℝ)) ≤ (((b ^ (2 ^ r) : ℕ) : ℝ)) := by
      push_cast
      exact hle3
    exact Nat.cast_le.mp hle3'
  have htower_le_N2 : tower b r ≤ N ^ 2 := by
    have hlt1 : (r : ℝ) - 1 < Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)) := by
      have := Nat.ceil_lt_add_one (le_of_lt hloglog_pos)
      linarith
    have hlt2 : (2 : ℝ) ^ ((r : ℝ) - 1) ≤ Real.logb (b : ℝ) (N : ℝ) :=
      le_of_lt ((Real.lt_logb_iff_rpow_lt (by norm_num) hlogbN_pos).mp hlt1)
    have hr_sub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr_pos, Nat.cast_one]
    rw [hr_sub, Real.rpow_natCast] at hlt2
    have hle3 : (N : ℝ) ≥ (b : ℝ) ^ ((2 ^ (r - 1) : ℕ) : ℝ) :=
      (Real.le_logb_iff_rpow_le hb_gt_one hN_pos).mp (by exact_mod_cast hlt2)
    rw [Real.rpow_natCast] at hle3
    have hle3' : ((b ^ (2 ^ (r - 1)) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact hle3
    have hnat3 : b ^ (2 ^ (r - 1)) ≤ N := Nat.cast_le.mp hle3'
    have hpow : b ^ (2 ^ r) = (b ^ (2 ^ (r - 1))) ^ 2 := by
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
      conv_lhs => rw [hr_eq, pow_succ, pow_mul]
    dsimp [tower]
    rw [hpow]
    exact Nat.pow_le_pow_left hnat3 2
  have hlogN_ge_three : 3 ≤ Real.log (N : ℝ) := by
    have hlogbN_eq : Real.logb (b : ℝ) (N : ℝ) = Real.log (N : ℝ) / Real.log (b : ℝ) := rfl
    rw [hlogbN_eq, le_div_iff₀ hlogb_pos] at hlogbN_ge_three
    nlinarith
  have hloglogN_ge_one : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have hexp : Real.exp 1 < Real.log (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) (le_of_lt hexp)
  have hlogbN_le_logN : Real.logb (b : ℝ) (N : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.logb]
    exact div_le_self (by linarith) (le_of_lt hlogb_gt_one)
  have hr_bound : (r : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (Real.log (N : ℝ)) := by
    have hceil_le : (r : ℝ) ≤ Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (le_of_lt hloglog_pos))
    have hlog_mono : Real.log (Real.logb (b : ℝ) (N : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log hlogbN_pos hlogbN_le_logN
    have hlogb2_le : Real.logb 2 (Real.logb (b : ℝ) (N : ℝ)) ≤
        (1 / Real.log 2) * Real.log (Real.log (N : ℝ)) := by
      rw [Real.logb, one_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hlog_mono (inv_nonneg.mpr (le_of_lt hlog2_pos))
    nlinarith
  exact ⟨hN_le_tower, htower_le_N2, hr_bound⟩

private lemma optimalTests_tower_three (r : ℕ) :
    optimalTests (tower 3 r) 3 ≤ 3 + 4 * r := by
  induction r with
  | zero =>
    rw [tower_zero]
    simpa using optimalTests_le_self (le_rfl : 3 ≤ 3)
  | succ r ih =>
    rw [tower_succ]
    have h3 : 3 ≤ tower 3 r := le_tower (by decide) r
    calc
      optimalTests (tower 3 r * tower 3 r) 3
          ≤ optimalTests (tower 3 r) 3 + 4 := optimalTests_sq_three_le h3
      _ ≤ (3 + 4 * r) + 4 := Nat.add_le_add_right ih 4
      _ = 3 + 4 * (r + 1) := by ring

private lemma optimalTests_isBigO_logLog_three :
    (fun N : ℕ ↦ (optimalTests N 3 : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ logLogExponent 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 4 * (1 / Real.log 2 + 1), Filter.eventually_atTop.mpr ⟨27, ?_⟩⟩
  intro N hN
  obtain ⟨hN_le, _, hr_bound⟩ := tower_ceil_bounds (b := 3) le_rfl hN
  set r := Nat.ceil (Real.logb 2 (Real.logb (3 : ℝ) (N : ℝ)))
  have h3N : 3 ≤ N := le_trans (by decide) hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_ge_three : 3 ≤ Real.log (N : ℝ) := by
    have hN_real : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog3 : 1 < Real.log 3 := log_gt_one_of_three_le (b := 3) le_rfl
    have h33 : ((3 : ℝ) ^ 3) ≤ (N : ℝ) := by linarith
    have hlog33 : Real.log ((3 : ℝ) ^ 3) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h33
    rw [Real.log_pow] at hlog33
    push_cast at hlog33
    linarith
  have hll_ge_one : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have hexp : Real.exp 1 < Real.log (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) (le_of_lt hexp)
  have hopt_nat : optimalTests N 3 ≤ 3 + 4 * r :=
    le_trans (optimalTests_mono_left h3N hN_le) (optimalTests_tower_three r)
  have hopt_real : (optimalTests N 3 : ℝ) ≤ 3 + 4 * (r : ℝ) := by exact_mod_cast hopt_nat
  have hexp3 : logLogExponent 3 = 1 := rfl
  rw [hexp3, pow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by linarith)]
  nlinarith

private lemma optimalTests_tower_succ {K N₁ : ℕ} (hK : 3 ≤ K) (hN₁ : K + 1 ≤ N₁) (r : ℕ) :
    optimalTests (tower N₁ r) (K + 1) ≤ N₁ + r * optimalTests (tower N₁ r) K ^ 2 := by
  induction r with
  | zero =>
    rw [tower_zero]
    simpa using optimalTests_le_self hN₁
  | succ r ih =>
    rw [tower_succ]
    have htr : K + 1 ≤ tower N₁ r := le_trans hN₁ (le_tower (by omega) r)
    have hmono_tr : tower N₁ r ≤ tower N₁ (r + 1) := tower_mono (by omega) (Nat.le_succ r)
    have hopt_mono : optimalTests (tower N₁ r) K ≤ optimalTests (tower N₁ (r + 1)) K :=
      optimalTests_mono_left (by omega) hmono_tr
    calc
      optimalTests (tower N₁ r * tower N₁ r) (K + 1)
          ≤ optimalTests (tower N₁ r) (K + 1) + optimalTests (tower N₁ r) K ^ 2 :=
            optimalTests_sq_le (by omega) htr
      _ ≤ (N₁ + r * optimalTests (tower N₁ r) K ^ 2) + optimalTests (tower N₁ r) K ^ 2 :=
            Nat.add_le_add_right ih _
      _ = N₁ + (r + 1) * optimalTests (tower N₁ r) K ^ 2 := by ring
      _ ≤ N₁ + (r + 1) * optimalTests (tower N₁ (r + 1)) K ^ 2 := by
            have hpow_mono : optimalTests (tower N₁ r) K ^ 2 ≤
                optimalTests (tower N₁ (r + 1)) K ^ 2 := Nat.pow_le_pow_left hopt_mono 2
            exact Nat.add_le_add_left (Nat.mul_le_mul_left (r + 1) hpow_mono) N₁
      _ = N₁ + (r + 1) * optimalTests (tower N₁ r * tower N₁ r) K ^ 2 := by
            rw [tower_succ]

/-- **Claim 5 (`Claim:Loglog`, Appendix F `Sec:Loglog`)**: For every fixed `K ≥ 3`,
`T(N, K) = O((log log N)^{2^{K - 2} - 1})`. -/
theorem optimalTests_isBigO_logLog {K : ℕ} (hK : 3 ≤ K) :
    (fun N : ℕ ↦ (optimalTests N K : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ logLogExponent K) := by
  induction K, hK using Nat.le_induction with
  | base => exact optimalTests_isBigO_logLog_three
  | succ K hK ih =>
    rw [Asymptotics.isBigO_iff] at ih ⊢
    obtain ⟨C₀, hEv⟩ := ih
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
    let C₁ : ℝ := max C₀ 1
    let N₁ : ℕ := max N₀ (max (K + 1) 4)
    have hN₁_ge_4 : 4 ≤ N₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hN₁_ge_3 : 3 ≤ N₁ := by omega
    have hN₁_ge_K1 : K + 1 ≤ N₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hN₁_ge_N₀ : N₀ ≤ N₁ := le_max_left _ _
    let C₂ : ℝ := 1 / Real.log 2 + 1
    let a : ℕ := logLogExponent K
    let C₃ : ℝ := (N₁ : ℝ) + C₂ * C₁ ^ 2 * (2 : ℝ) ^ (2 * a)
    refine ⟨C₃, Filter.eventually_atTop.mpr ⟨N₁ ^ 3, ?_⟩⟩
    intro N hN
    obtain ⟨hN_le, hN'_le_N2, hr_bound⟩ := tower_ceil_bounds hN₁_ge_3 hN
    set r' := Nat.ceil (Real.logb 2 (Real.logb (N₁ : ℝ) (N : ℝ)))
    set N' := tower N₁ r'
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt_one : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hN₁_le_N : N₁ ≤ N := le_trans (Nat.le_self_pow (by decide) N₁) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hN₁_le_N)
    have hN_le_N' : N ≤ N' := hN_le
    have hN'_ge_N₀ : N₀ ≤ N' := le_trans hN₁_ge_N₀ (le_trans hN₁_le_N hN_le_N')
    have hlogN_ge_three : 3 ≤ Real.log (N : ℝ) := by
      have hlogN₁ : 1 < Real.log (N₁ : ℝ) := log_gt_one_of_three_le hN₁_ge_3
      have hN₁3_real : ((N₁ : ℝ) ^ 3) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog_cube : Real.log ((N₁ : ℝ) ^ 3) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) hN₁3_real
      rw [Real.log_pow] at hlog_cube
      push_cast at hlog_cube
      linarith
    have hllN_ge_one : 1 ≤ Real.log (Real.log (N : ℝ)) := by
      have hexp : Real.exp 1 < Real.log (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) (le_of_lt hexp)
    have hllN'_ge_one : 1 ≤ Real.log (Real.log (N' : ℝ)) := by
      have hN_real : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN_le_N'
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (N' : ℝ) := Real.log_le_log hN_pos hN_real
      exact le_trans hllN_ge_one (Real.log_le_log (by linarith) hlog_le)
    have hllN'_le : Real.log (Real.log (N' : ℝ)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have hN'_real : (N' : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hN'_le_N2
      have hN'_pos : (0 : ℝ) < (N' : ℝ) := by
        linarith [show (N : ℝ) ≤ (N' : ℝ) by exact_mod_cast hN_le_N']
      have hlogN'_le : Real.log (N' : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        calc
          Real.log (N' : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hN'_pos hN'_real
          _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
      have hlogN'_pos : 0 < Real.log (N' : ℝ) := by
        have : Real.log (N : ℝ) ≤ Real.log (N' : ℝ) :=
          Real.log_le_log hN_pos (by exact_mod_cast hN_le_N')
        linarith
      calc
        Real.log (Real.log (N' : ℝ)) ≤ Real.log (2 * Real.log (N : ℝ)) :=
          Real.log_le_log hlogN'_pos hlogN'_le
        _ = Real.log 2 + Real.log (Real.log (N : ℝ)) :=
          Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log (Real.log (N : ℝ)) := by linarith
    have hIH_N' : (optimalTests N' K : ℝ) ≤ C₁ * (Real.log (Real.log (N' : ℝ))) ^ a := by
      have h := hN₀ N' hN'_ge_N₀
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (by linarith) a)] at h
      have hC : C₀ ≤ C₁ := le_max_left _ _
      exact le_trans h (mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) a))
    have hIH_N : (optimalTests N' K : ℝ) ≤ C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ a := by
      have hC₁_nonneg : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
      refine le_trans hIH_N' (mul_le_mul_of_nonneg_left ?_ hC₁_nonneg)
      exact pow_le_pow_left₀ (by linarith) hllN'_le a
    have htower_nat : optimalTests N (K + 1) ≤ N₁ + r' * optimalTests N' K ^ 2 :=
      le_trans (optimalTests_mono_left (le_trans hN₁_ge_K1 hN₁_le_N) hN_le_N')
        (optimalTests_tower_succ hK hN₁_ge_K1 r')
    have htower_real : (optimalTests N (K + 1) : ℝ) ≤
        (N₁ : ℝ) + (r' : ℝ) * (optimalTests N' K : ℝ) ^ 2 := by
      exact_mod_cast htower_nat
    have hexp_eq : 2 * a + 1 = logLogExponent (K + 1) := by
      dsimp [a, logLogExponent]
      have hpow_ge : 2 ≤ 2 ^ (K - 2) := by
        have h1 : 1 ≤ K - 2 := by omega
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (K - 2) := Nat.pow_le_pow_right (by decide) h1
      have hsub_eq : K + 1 - 2 = (K - 2) + 1 := by omega
      rw [hsub_eq, pow_succ]
      omega
    have hexp_ge_one : 1 ≤ logLogExponent (K + 1) := by
      omega
    have hll_pow_ge_one : 1 ≤ (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) :=
      one_le_pow₀ hllN_ge_one
    have hC₂_nonneg : 0 ≤ C₂ := by positivity
    have hmain : (optimalTests N (K + 1) : ℝ) ≤
        C₃ * (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) := by
      calc
        (optimalTests N (K + 1) : ℝ)
            ≤ (N₁ : ℝ) + (r' : ℝ) * (optimalTests N' K : ℝ) ^ 2 := htower_real
        _ ≤ (N₁ : ℝ) + (C₂ * Real.log (Real.log (N : ℝ))) *
              (C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ a) ^ 2 := by
              have hsq : (optimalTests N' K : ℝ) ^ 2 ≤
                  (C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ a) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hIH_N 2
              gcongr
        _ = (N₁ : ℝ) + (C₂ * C₁ ^ 2 * (2 : ℝ) ^ (2 * a)) *
              (Real.log (Real.log (N : ℝ))) ^ (2 * a + 1) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ']
              ring
        _ = (N₁ : ℝ) + (C₂ * C₁ ^ 2 * (2 : ℝ) ^ (2 * a)) *
              (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) := by
              rw [hexp_eq]
        _ ≤ (N₁ : ℝ) * (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) +
              (C₂ * C₁ ^ 2 * (2 : ℝ) ^ (2 * a)) *
                (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) := by
              gcongr
              nlinarith [show (0 : ℝ) ≤ (N₁ : ℝ) by positivity]
        _ = C₃ * (Real.log (Real.log (N : ℝ))) ^ logLogExponent (K + 1) := by
              dsimp [C₃]
              ring
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
    exact hmain

end Papers.arxiv_2405_17917
