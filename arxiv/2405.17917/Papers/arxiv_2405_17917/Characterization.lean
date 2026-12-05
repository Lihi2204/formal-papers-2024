module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Mirza, Nikhil Karamchandani, Niranjan
   Balachandran, "Cascaded Group Testing", arXiv:2405.17917 (v1),
   https://arxiv.org/abs/2405.17917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17917.Basic
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Cascaded Group Testing: Feasibility Characterization and Systematic Form

Formalization of Section 4 (`Sec:NonAd`), Section 5.1 (`Sec:Opt`), Appendix A (`Sec:App1`), and
Appendix B (`Proof:Thm2`) of Mirza, Karamchandani, and Balachandran, *Cascaded Group Testing*
(`arXiv:2405.17917v1`), proved under standard Lean axioms.

## Main declarations

- `TestingDesign.isFeasible_iff_forall_card_eq` and
  `TestingDesign.isFeasible_iff_one_le_firstCount`: necessary and sufficient combinatorial
  characterization of `(V, K)`-feasibility (Theorem 1 and Equation (2)).
- `TestingDesign.isFeasible_of_le` and `TestingDesign.isFeasible_extendToFinPerm`: monotonicity of
  feasibility in `K` and preservation under extending tests on `Fin N` to full permutations.
- `TestingDesign.reconstruct` and `TestingDesign.reconstruct_response_eq`: exact non-adaptive
  recovery algorithm for feasible designs (Claim 1, Section 4.1).
- `TestingDesign.IsOptimal`, `singletonDesign`, `optimalTests`, `optimalTests_le_card`,
  `exists_isFeasible_card_eq_optimalTests`, `optimalTests_le_self`, `optimalTests_mono_left`,
  `optimalTests_mono_right`, and `optimalTests_eq_of_fintype`: optimal testing designs and minimum
  feasible test count `T(N, K)` with its basic monotonicity and universe-invariance properties
  (Definition 1).
- `TestingDesign.IsSystematic`: systematic form predicate requiring nonempty tests whose first
  items do not appear in any other test (Definition 2).
- `TestingDesign.isFeasible_erase_head` and `TestingDesign.exists_isSystematic_isFeasible`:
  erasing `min(t_l)` from all other tests preserves feasibility and reduces every feasible design
  to a systematic feasible design of no larger size (Lemma 1 and Theorem 2, Appendix B).
- `example_5_1` and `optimalTests_eq_min_systematic`: worked illustration for `N = 4, K = 3` and
  attained minimum characterization over systematic designs (Example 5.1 and Corollary 1).

## Source correspondence

- `Sec:NonAd` (Section 4) and Appendix A (`Sec:App1`):
  `TestingDesign.isFeasible_iff_forall_card_eq`, `TestingDesign.isFeasible_of_le`,
  `TestingDesign.isFeasible_extendToFinPerm`.
- Section 4.1 (`Claim 1`): `TestingDesign.reconstruct`, `TestingDesign.reconstruct_response_eq`.
- `Sec:Opt` (Section 5, Definition 1 and Equation (2)): `TestingDesign.IsOptimal`,
  `TestingDesign.isFeasible_iff_one_le_firstCount`, `singletonDesign`, `optimalTests`,
  `optimalTests_le_card`, `exists_isFeasible_card_eq_optimalTests`, `optimalTests_le_self`,
  `optimalTests_mono_left`, `optimalTests_mono_right`, `optimalTests_eq_of_fintype`.
- Section 5.1 and Appendix B (`Proof:Thm2`): `TestingDesign.IsSystematic`,
  `TestingDesign.isFeasible_erase_head`, `TestingDesign.exists_isSystematic_isFeasible`,
  `example_5_1`, `optimalTests_eq_min_systematic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17917

namespace CascadedTest

variable {V W : Type*}

/-- Transport a cascaded test along an equivalence `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (t : CascadedTest V) : CascadedTest W where
  items := t.items.map e
  nodup := t.nodup.map e.injective

theorem mapEquiv_def (e : V ≃ W) (t : CascadedTest V) :
    (t.mapEquiv e).items = t.items.map e :=
  rfl

@[simp]
theorem mem_mapEquiv_iff (e : V ≃ W) (t : CascadedTest V) (y : W) :
    y ∈ t.mapEquiv e ↔ e.symm y ∈ t := by
  simp only [mem_iff_mem_items, mapEquiv, List.mem_map]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

theorem outcome_mapEquiv [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (t : CascadedTest V) (S : Finset W) :
    (t.mapEquiv e).outcome S = (t.outcome (S.map e.symm.toEmbedding)).map e := by
  simp only [outcome_def, mapEquiv]
  induction t.items with
  | nil => simp
  | cons a l ih =>
    by_cases ha : e a ∈ S
    · have ha' : a ∈ S.map e.symm.toEmbedding := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨e a, ha, e.symm_apply_apply a⟩
      rw [List.map_cons, List.filter_cons, decide_eq_true ha, List.filter_cons,
        decide_eq_true ha']
      rfl
    · have ha' : a ∉ S.map e.symm.toEmbedding := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
        intro y hy hyx
        have hy' : e (e.symm y) ∈ S := by simpa using hy
        rw [hyx] at hy'
        exact ha hy'
      rw [List.map_cons, List.filter_cons, decide_eq_false ha, List.filter_cons,
        decide_eq_false ha']
      exact ih

/-- Restrict a cascaded test on `Fin N₂` to `Fin N₁` for `N₁ ≤ N₂` by keeping items `< N₁`. -/
def restrictFin {N₁ N₂ : ℕ} (_hN : N₁ ≤ N₂) (t : CascadedTest (Fin N₂)) :
    CascadedTest (Fin N₁) where
  items := t.items.filterMap fun x ↦ if hx : x.1 < N₁ then some ⟨x.1, hx⟩ else none
  nodup := by
    refine t.nodup.filterMap ?_
    intro a b y ha hb
    by_cases ha' : a.1 < N₁ <;> by_cases hb' : b.1 < N₁ <;>
      simp only [ha', hb', ↓reduceDIte, Option.mem_def, Option.some.injEq,
        reduceCtorEq] at ha hb
    exact Fin.ext ((Fin.mk.inj ha).trans (Fin.mk.inj hb).symm)

theorem restrictFin_def {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (t : CascadedTest (Fin N₂)) :
    (t.restrictFin hN).items =
      t.items.filterMap fun x ↦ if hx : x.1 < N₁ then some ⟨x.1, hx⟩ else none :=
  rfl

theorem outcome_castLE {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (t : CascadedTest (Fin N₂))
    (S : Finset (Fin N₁)) :
    t.outcome (S.map (Fin.castLEEmb hN)) = ((t.restrictFin hN).outcome S).map (Fin.castLE hN) := by
  have hfilt : t.items.filter (· ∈ S.map (Fin.castLEEmb hN)) =
      ((t.restrictFin hN).items.filter (· ∈ S)).map (Fin.castLE hN) := by
    rw [restrictFin_def]
    induction t.items with
    | nil => simp
    | cons a l ih =>
      rw [List.filterMap_cons]
      split_ifs with ha
      · dsimp only
        let y : Fin N₁ := ⟨a.1, ha⟩
        have hay : Fin.castLE hN y = a := Fin.ext rfl
        have hmem : a ∈ S.map (Fin.castLEEmb hN) ↔ y ∈ S := by
          rw [← hay, Finset.mem_map]
          exact ⟨by rintro ⟨z, hz, hzx⟩; cases Fin.castLE_injective hN hzx; exact hz,
            fun hy ↦ ⟨y, hy, rfl⟩⟩
        by_cases hyS : y ∈ S
        · have haS : a ∈ S.map (Fin.castLEEmb hN) := hmem.mpr hyS
          rw [List.filter_cons, decide_eq_true haS, List.filter_cons, decide_eq_true hyS]
          simp only [ite_true, List.map_cons, ih]
          exact congrArg (· :: _) hay.symm
        · have haS : a ∉ S.map (Fin.castLEEmb hN) := fun h ↦ hyS (hmem.mp h)
          rw [List.filter_cons, decide_eq_false haS, List.filter_cons, decide_eq_false hyS]
          exact ih
      · dsimp only
        have haS : a ∉ S.map (Fin.castLEEmb hN) := by
          simp only [Finset.mem_map, Fin.coe_castLEEmb, not_exists, not_and]
          intro z _ hza
          exact ha (hza ▸ z.2)
        rw [List.filter_cons, decide_eq_false haS]
        exact ih
  simp only [outcome_def, hfilt, List.head?_map]

end CascadedTest

namespace TestingDesign

variable {V W : Type*}

private lemma exists_superset_card_eq_univ {V : Type*} [Fintype V] :
    ∀ {K : ℕ} {A : Finset V}, A.card ≤ K → K ≤ Fintype.card V →
      ∃ Kset : Finset V, A ⊆ Kset ∧ Kset.card = K := by
  classical
  intro K
  induction K with
  | zero =>
    intro A hA _
    exact ⟨A, subset_rfl, Nat.eq_zero_of_le_zero hA⟩
  | succ k ih =>
    intro A hA hkV
    rcases Nat.eq_or_lt_of_le hA with hcard | hlt
    · exact ⟨A, subset_rfl, hcard⟩
    · have hkV' : k ≤ Fintype.card V := Nat.le_of_succ_le hkV
      obtain ⟨B, hAB, hBcard⟩ := ih (Nat.lt_succ_iff.mp hlt) hkV'
      have hB_lt : B.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, hBcard]
        exact hkV
      have hnonempty : (Finset.univ \ B).Nonempty := Finset.sdiff_nonempty.mpr (by
        intro huniv
        exact Nat.not_lt_of_le (Finset.card_le_card huniv) hB_lt)
      obtain ⟨x, hx⟩ := hnonempty
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      refine ⟨insert x B, Finset.Subset.trans hAB (Finset.subset_insert x B), ?_⟩
      rw [Finset.card_insert_of_notMem hxB, hBcard]

/-! ### Theorem 1 (`Thm:Equivalence`) and Feasibility Properties -/

/-- **Theorem 1 (`Thm:Equivalence`, Appendix A)**: For `1 ≤ K ≤ |V|`, a testing design `𝒯` is
`(V, K)`-feasible if and only if for every subset `S ⊆ V` of size `K` and every `v ∈ S`, some
test `t ∈ 𝒯` outputs `v` on `S`. -/
theorem isFeasible_iff_forall_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (𝒯 : TestingDesign V) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V) :
    𝒯.IsFeasible K ↔
      ∀ S : Finset V, S.card = K → ∀ v ∈ S, ∃ t ∈ 𝒯, t.outcome S = some v := by
  constructor
  · intro hfeas S hS v hv
    by_contra! hno
    let S' := S.erase v
    have hS'_card : S'.card ≤ K := by
      have hcard : S'.card = K - 1 := by
        simpa [S', hS] using Finset.card_erase_of_mem hv
      omega
    have hresp : 𝒯.response S = 𝒯.response S' := by
      funext ⟨t, ht⟩
      simp only [response_def]
      by_cases hvt : v ∈ t
      · have hne_none : t.outcome S ≠ none := by
          intro hnone
          exact (CascadedTest.outcome_eq_none_iff t S).mp hnone v hvt hv
        cases hout : t.outcome S with
        | none => exact absurd hout hne_none
        | some u =>
          have hu_mem := CascadedTest.mem_of_outcome_eq_some hout
          have huv : u ≠ v := fun h ↦ hno t ht (h ▸ hout)
          have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu_mem.2⟩
          exact (CascadedTest.outcome_eq_some_of_subset (Finset.erase_subset v S) hout huS').symm
      · have hfilt : t.items.filter (· ∈ S) = t.items.filter (· ∈ S') := by
          apply List.filter_congr
          intro x hx
          have hxv : x ≠ v := fun h ↦ hvt (h ▸ hx)
          simp [S', Finset.mem_erase, hxv]
        simp [CascadedTest.outcome_def, hfilt]
    have hSS' : S = S' := hfeas (by simp [hS]) hS'_card hresp
    have : v ∈ S' := hSS' ▸ hv
    exact Finset.notMem_erase v S this
  · intro hcond S₁ hS₁ S₂ hS₂ hresp
    have hsub : ∀ {A B : Finset V}, A.card ≤ K → 𝒯.response A = 𝒯.response B → A ⊆ B := by
      intro A B hA hAB x hxA
      obtain ⟨Kset, hAK, hKcard⟩ := exists_superset_card_eq_univ hA hKN
      obtain ⟨t, ht, houtK⟩ := hcond Kset hKcard x (hAK hxA)
      have houtA : t.outcome A = some x :=
        CascadedTest.outcome_eq_some_of_subset hAK houtK hxA
      have houtB : t.outcome B = some x := by
        have h := congr_fun hAB ⟨t, ht⟩
        simpa [response_def, houtA] using h.symm
      exact (CascadedTest.mem_of_outcome_eq_some houtB).2
    exact Finset.Subset.antisymm (hsub hS₁ hresp) (hsub hS₂ hresp.symm)

/-- Equation (2) of Section 5: equivalent form of Theorem 1 in terms of `firstCount`. -/
theorem isFeasible_iff_one_le_firstCount {V : Type*} [Fintype V] [DecidableEq V]
    (𝒯 : TestingDesign V) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V) :
    𝒯.IsFeasible K ↔
      ∀ S : Finset V, S.card = K → ∀ v ∈ S, 1 ≤ 𝒯.firstCount S v := by
  rw [𝒯.isFeasible_iff_forall_card_eq hK1 hKN]
  simp only [firstCount_def, Finset.one_le_card, Finset.filter_nonempty_iff]

/-- Feasibility is downward-closed in the defective bound `K`. -/
theorem isFeasible_of_le [DecidableEq V] {𝒯 : TestingDesign V}
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (hfeas : 𝒯.IsFeasible K₂) : 𝒯.IsFeasible K₁ :=
  hfeas.mono fun _ hS ↦ le_trans hS hK

/-- Extend every test in a design on `Fin N` to a full-universe permutation test. -/
def extendToFinPerm {N : ℕ} (𝒯 : TestingDesign (Fin N)) : TestingDesign (Fin N) :=
  𝒯.image CascadedTest.extendToFinPerm

theorem extendToFinPerm_def {N : ℕ} (𝒯 : TestingDesign (Fin N)) :
    𝒯.extendToFinPerm = 𝒯.image CascadedTest.extendToFinPerm :=
  rfl

theorem card_extendToFinPerm_le {N : ℕ} (𝒯 : TestingDesign (Fin N)) :
    𝒯.extendToFinPerm.card ≤ 𝒯.card :=
  Finset.card_image_le

/-- Extending every test in a design on `Fin N` via `CascadedTest.extendToFinPerm` preserves
`(N, K)`-feasibility without increasing cardinality. -/
theorem isFeasible_extendToFinPerm {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    {𝒯 : TestingDesign (Fin N)} (hfeas : 𝒯.IsFeasible K) :
    𝒯.extendToFinPerm.IsFeasible K ∧ 𝒯.extendToFinPerm.card ≤ 𝒯.card := by
  refine ⟨?_, card_extendToFinPerm_le 𝒯⟩
  have hKN' : K ≤ Fintype.card (Fin N) := by simpa using hKN
  rw [isFeasible_iff_forall_card_eq _ hK1 hKN']
  intro S hS v hv
  obtain ⟨t, ht, hout⟩ := (𝒯.isFeasible_iff_forall_card_eq hK1 hKN').mp hfeas S hS v hv
  exact ⟨t.extendToFinPerm, Finset.mem_image_of_mem _ ht,
    CascadedTest.outcome_extendToFinPerm_eq_some hout⟩

/-! ### Claim 1 (Section 4.1): Non-Adaptive Reconstruction Algorithm -/

/-- Non-adaptive reconstruction map sending an outcome vector `y` to `{y_i : y_i ≠ 0}`
(Claim 1, Section 4.1). -/
def reconstruct [DecidableEq V] (𝒯 : TestingDesign V) (y : 𝒯 → Option V) : Finset V :=
  𝒯.attach.biUnion fun t ↦ (y t).toFinset

theorem reconstruct_def [DecidableEq V] (𝒯 : TestingDesign V) (y : 𝒯 → Option V) :
    𝒯.reconstruct y = 𝒯.attach.biUnion fun t ↦ (y t).toFinset :=
  rfl

/-- **Claim 1 (Section 4.1)**: For any `(V, K)`-feasible design `𝒯` and any defective subset `S`
of cardinality at most `K`, `𝒯.reconstruct (𝒯.response S) = S`. -/
theorem reconstruct_response_eq {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : TestingDesign V} {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V)
    (hfeas : 𝒯.IsFeasible K) {S : Finset V} (hS : S.card ≤ K) :
    𝒯.reconstruct (𝒯.response S) = S := by
  ext x
  simp only [reconstruct_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Option.mem_toFinset, Subtype.exists]
  constructor
  · rintro ⟨t, _, hout⟩
    exact (CascadedTest.mem_of_outcome_eq_some hout).2
  · intro hxS
    obtain ⟨Kset, hSK, hKcard⟩ := exists_superset_card_eq_univ hS hKN
    obtain ⟨t, ht, houtK⟩ :=
      (𝒯.isFeasible_iff_forall_card_eq hK1 hKN).mp hfeas Kset hKcard x (hSK hxS)
    exact ⟨t, ht, CascadedTest.outcome_eq_some_of_subset hSK houtK hxS⟩

/-- **Definition 1 (`Sec:Opt`)**: A testing design `𝒯*` on `V` is `(V, K)`-optimal if it is
`(V, K)`-feasible and has size at most that of every `(V, K)`-feasible design on `V`. -/
def IsOptimal [DecidableEq V] (K : ℕ) (𝒯star : TestingDesign V) : Prop :=
  𝒯star.IsFeasible K ∧ ∀ 𝒯 : TestingDesign V, 𝒯.IsFeasible K → 𝒯star.card ≤ 𝒯.card

theorem isOptimal_def [DecidableEq V] (K : ℕ) (𝒯star : TestingDesign V) :
    𝒯star.IsOptimal K ↔
      𝒯star.IsFeasible K ∧ ∀ 𝒯 : TestingDesign V, 𝒯.IsFeasible K → 𝒯star.card ≤ 𝒯.card :=
  Iff.rfl

end TestingDesign

/-! ### Definition 1 (`Sec:Opt`): Optimal Testing Design Size `T(N, K)` -/

/-- The trivial singleton testing design `{(0), (1), …, (N - 1)}` of size `N` on `Fin N`. -/
def singletonDesign (N : ℕ) : TestingDesign (Fin N) :=
  Finset.univ.image fun v : Fin N ↦ ⟨[v], List.nodup_singleton v⟩

theorem singletonDesign_def (N : ℕ) :
    singletonDesign N = Finset.univ.image fun v : Fin N ↦ ⟨[v], List.nodup_singleton v⟩ :=
  rfl

theorem card_singletonDesign (N : ℕ) : (singletonDesign N).card = N := by
  rw [singletonDesign_def, Finset.card_image_of_injective]
  · exact Finset.card_fin N
  · intro a b hab
    exact List.singleton_inj.mp (CascadedTest.ext_iff.mp hab)

theorem isFeasible_singletonDesign (N K : ℕ) : (singletonDesign N).IsFeasible K := by
  intro S₁ _ S₂ _ hresp
  ext v
  let tv : CascadedTest (Fin N) := ⟨[v], List.nodup_singleton v⟩
  have htv : tv ∈ singletonDesign N := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have h := congr_fun hresp ⟨tv, htv⟩
  simp only [TestingDesign.response_def, CascadedTest.outcome_def, tv, List.filter_cons,
    List.filter_nil] at h
  by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂ <;> simp [hv₁, hv₂] at h ⊢

/-- **Definition 1 (`Sec:Opt`)**: `optimalTests N K` is `T(N, K)`, the minimum cardinality of a
`(Fin N, K)`-feasible testing design when `K ≤ N`, and `0` otherwise. -/
noncomputable def optimalTests (N K : ℕ) : ℕ :=
  if K ≤ N then by
    classical
    exact Nat.find (p := fun m ↦ ∃ 𝒯 : TestingDesign (Fin N), 𝒯.IsFeasible K ∧ 𝒯.card = m)
      ⟨N, singletonDesign N, isFeasible_singletonDesign N K, card_singletonDesign N⟩
  else 0

theorem optimalTests_le_card {N K : ℕ} (hKN : K ≤ N)
    {𝒯 : TestingDesign (Fin N)} (hfeas : 𝒯.IsFeasible K) :
    optimalTests N K ≤ 𝒯.card := by
  classical
  simp only [optimalTests]
  split_ifs
  exact Nat.find_le ⟨𝒯, hfeas, rfl⟩

theorem exists_isFeasible_card_eq_optimalTests {N K : ℕ} (hKN : K ≤ N) :
    ∃ 𝒯 : TestingDesign (Fin N), 𝒯.IsFeasible K ∧ 𝒯.card = optimalTests N K := by
  classical
  simp only [optimalTests]
  split_ifs
  exact Nat.find_spec (p := fun m ↦ ∃ 𝒯 : TestingDesign (Fin N), 𝒯.IsFeasible K ∧ 𝒯.card = m)
    ⟨N, singletonDesign N, isFeasible_singletonDesign N K, card_singletonDesign N⟩

theorem optimalTests_le_self {N K : ℕ} (hKN : K ≤ N) : optimalTests N K ≤ N := by
  calc
    optimalTests N K ≤ (singletonDesign N).card :=
      optimalTests_le_card hKN (isFeasible_singletonDesign N K)
    _ = N := card_singletonDesign N

/-- Monotonicity of `T(N, K)` in the population size `N`. -/
theorem optimalTests_mono_left {K N₁ N₂ : ℕ} (hKN₁ : K ≤ N₁) (hN : N₁ ≤ N₂) :
    optimalTests N₁ K ≤ optimalTests N₂ K := by
  have hKN₂ : K ≤ N₂ := le_trans hKN₁ hN
  obtain ⟨𝒯₂, hfeas₂, hcard₂⟩ := exists_isFeasible_card_eq_optimalTests hKN₂
  let 𝒯₁ : TestingDesign (Fin N₁) := 𝒯₂.image (CascadedTest.restrictFin hN)
  have hfeas₁ : 𝒯₁.IsFeasible K := by
    intro S₁ hS₁ S₂ hS₂ hresp
    have hmap : 𝒯₂.response (S₁.map (Fin.castLEEmb hN)) =
        𝒯₂.response (S₂.map (Fin.castLEEmb hN)) := by
      funext ⟨t, ht⟩
      simp only [TestingDesign.response_def, CascadedTest.outcome_castLE]
      have h := congr_fun hresp ⟨t.restrictFin hN, Finset.mem_image_of_mem _ ht⟩
      exact congrArg (Option.map (Fin.castLE hN)) h
    have hS₁' : (S₁.map (Fin.castLEEmb hN)).card ≤ K := by simpa using hS₁
    have hS₂' : (S₂.map (Fin.castLEEmb hN)).card ≤ K := by simpa using hS₂
    exact Finset.map_inj.mp (hfeas₂ hS₁' hS₂' hmap)
  calc
    optimalTests N₁ K ≤ 𝒯₁.card := optimalTests_le_card hKN₁ hfeas₁
    _ ≤ 𝒯₂.card := Finset.card_image_le
    _ = optimalTests N₂ K := hcard₂

/-- Monotonicity of `T(N, K)` in the defective bound `K`. -/
theorem optimalTests_mono_right {N K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (hKN : K₂ ≤ N) :
    optimalTests N K₁ ≤ optimalTests N K₂ := by
  obtain ⟨𝒯₂, hfeas₂, hcard₂⟩ := exists_isFeasible_card_eq_optimalTests hKN
  calc
    optimalTests N K₁ ≤ 𝒯₂.card :=
      optimalTests_le_card (le_trans hK hKN) (𝒯₂.isFeasible_of_le hK hfeas₂)
    _ = optimalTests N K₂ := hcard₂

namespace TestingDesign

variable {V W : Type*}

/-- Transport a testing design along an equivalence `e : V ≃ W`. -/
def mapEquiv [DecidableEq W] (e : V ≃ W) (𝒯 : TestingDesign V) : TestingDesign W :=
  𝒯.image (CascadedTest.mapEquiv e)

theorem mapEquiv_def [DecidableEq W] (e : V ≃ W) (𝒯 : TestingDesign V) :
    𝒯.mapEquiv e = 𝒯.image (CascadedTest.mapEquiv e) :=
  rfl

theorem card_mapEquiv [DecidableEq W] (e : V ≃ W) (𝒯 : TestingDesign V) :
    (𝒯.mapEquiv e).card = 𝒯.card := by
  rw [mapEquiv_def, Finset.card_image_of_injective]
  intro t₁ t₂ h
  ext1
  exact List.map_injective_iff.mpr e.injective (CascadedTest.ext_iff.mp h)

theorem isFeasible_mapEquiv [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    {𝒯 : TestingDesign V} {K : ℕ} (hfeas : 𝒯.IsFeasible K) :
    (𝒯.mapEquiv e).IsFeasible K := by
  intro S₁ hS₁ S₂ hS₂ hresp
  have hpre : 𝒯.response (S₁.map e.symm.toEmbedding) = 𝒯.response (S₂.map e.symm.toEmbedding) := by
    funext ⟨t, ht⟩
    have h := congr_fun hresp ⟨t.mapEquiv e, Finset.mem_image_of_mem _ ht⟩
    simp only [response_def, CascadedTest.outcome_mapEquiv] at h
    exact Option.map_injective e.injective h
  have hS₁' : (S₁.map e.symm.toEmbedding).card ≤ K := by simpa using hS₁
  have hS₂' : (S₂.map e.symm.toEmbedding).card ≤ K := by simpa using hS₂
  exact Finset.map_inj.mp (hfeas hS₁' hS₂' hpre)

end TestingDesign

/-- Universe invariance of `optimalTests N K`: for any finite universe `V` with `|V| = N` and any
`K ≤ N`, `optimalTests N K` is attained by a feasible design on `V` and bounds every feasible
design on `V` from below. -/
theorem optimalTests_eq_of_fintype {V : Type*} [Fintype V] [DecidableEq V]
    {N K : ℕ} (hV : Fintype.card V = N) (hKN : K ≤ N) :
    (∃ 𝒯 : TestingDesign V, 𝒯.IsFeasible K ∧ 𝒯.card = optimalTests N K) ∧
      ∀ 𝒯 : TestingDesign V, 𝒯.IsFeasible K → optimalTests N K ≤ 𝒯.card := by
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hV
  refine ⟨?_, ?_⟩
  · obtain ⟨𝒯₀, hfeas₀, hcard₀⟩ := exists_isFeasible_card_eq_optimalTests hKN
    refine ⟨𝒯₀.mapEquiv e.symm, 𝒯₀.isFeasible_mapEquiv e.symm hfeas₀, ?_⟩
    rw [TestingDesign.card_mapEquiv, hcard₀]
  · intro 𝒯 hfeas
    calc
      optimalTests N K ≤ (𝒯.mapEquiv e).card :=
        optimalTests_le_card hKN (𝒯.isFeasible_mapEquiv e hfeas)
      _ = 𝒯.card := TestingDesign.card_mapEquiv e 𝒯

/-! ### Definition 2, Lemma 1, Theorem 2, Example 5.1, and Corollary 1 (`Sec:Opt`) -/

namespace TestingDesign

variable {V : Type*}

/-- **Definition 2 (Section 5.1)**: A testing design `𝒯` is in systematic form if every test in
`𝒯` is nonempty and the first item `min(t₁)` of any test `t₁ ∈ 𝒯` does not appear in any other
test `t₂ ∈ 𝒯 \ {t₁}`. -/
def IsSystematic (𝒯 : TestingDesign V) : Prop :=
  (∀ t ∈ 𝒯, t.items ≠ []) ∧
    ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → ∀ u, t₁.head? = some u → u ∉ t₂

theorem isSystematic_def (𝒯 : TestingDesign V) :
    𝒯.IsSystematic ↔
      (∀ t ∈ 𝒯, t.items ≠ []) ∧
        ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → ∀ u, t₁.head? = some u → u ∉ t₂ :=
  Iff.rfl

/-- Erase `u` from every test in `𝒯` except `t_l`. -/
def eraseExcept [DecidableEq V] (𝒯 : TestingDesign V) (t_l : CascadedTest V) (u : V) :
    TestingDesign V :=
  𝒯.image fun t ↦ if t = t_l then t else t.erase u

theorem eraseExcept_def [DecidableEq V] (𝒯 : TestingDesign V) (t_l : CascadedTest V) (u : V) :
    𝒯.eraseExcept t_l u = 𝒯.image fun t ↦ if t = t_l then t else t.erase u :=
  rfl

theorem card_eraseExcept_le [DecidableEq V] (𝒯 : TestingDesign V) (t_l : CascadedTest V) (u : V) :
    (𝒯.eraseExcept t_l u).card ≤ 𝒯.card :=
  Finset.card_image_le

/-- **Lemma 1 (`lemma1`, Appendix B)**: Erasing the first item `u = min(t_l)` of a nonempty test
`t_l ∈ 𝒯` from all other tests `t ≠ t_l` preserves `(V, K)`-feasibility and does not increase
cardinality. -/
theorem isFeasible_erase_head {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : TestingDesign V} {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V)
    (hfeas : 𝒯.IsFeasible K) {t_l : CascadedTest V} (htl : t_l ∈ 𝒯)
    {u : V} (hhead : t_l.head? = some u) :
    (𝒯.eraseExcept t_l u).IsFeasible K ∧ (𝒯.eraseExcept t_l u).card ≤ 𝒯.card := by
  refine ⟨?_, card_eraseExcept_le 𝒯 t_l u⟩
  rw [isFeasible_iff_forall_card_eq _ hK1 hKN]
  intro S hS v hv
  by_cases huS : u ∈ S
  · by_cases hvu : v = u
    · subst hvu
      refine ⟨t_l, ?_, CascadedTest.outcome_of_head?_eq_some hhead huS⟩
      have hmem := Finset.mem_image_of_mem (fun t ↦ if t = t_l then t else t.erase v) htl
      simpa [eraseExcept_def] using hmem
    · obtain ⟨t, ht, hout⟩ := (𝒯.isFeasible_iff_forall_card_eq hK1 hKN).mp hfeas S hS v hv
      refine ⟨if t = t_l then t else t.erase u, Finset.mem_image_of_mem _ ht, ?_⟩
      split_ifs with htt
      · exact hout
      · exact CascadedTest.outcome_erase_eq_of_ne hvu hout
  · obtain ⟨t, ht, hout⟩ := (𝒯.isFeasible_iff_forall_card_eq hK1 hKN).mp hfeas S hS v hv
    refine ⟨if t = t_l then t else t.erase u, Finset.mem_image_of_mem _ ht, ?_⟩
    split_ifs with htt
    · exact hout
    · rw [CascadedTest.outcome_erase_of_notMem huS, hout]

private theorem isFeasible_filter_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : TestingDesign V} {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V)
    (hfeas : 𝒯.IsFeasible K) :
    TestingDesign.IsFeasible K (𝒯.filter fun t ↦ t.items ≠ []) := by
  rw [TestingDesign.isFeasible_iff_forall_card_eq _ hK1 hKN]
  intro S hS v hv
  obtain ⟨t, ht, hout⟩ := (𝒯.isFeasible_iff_forall_card_eq hK1 hKN).mp hfeas S hS v hv
  have hne : t.items ≠ [] := by
    intro hemp
    have hvmem := (CascadedTest.mem_of_outcome_eq_some hout).1
    simp [CascadedTest.mem_iff_mem_items, hemp] at hvmem
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, hne⟩, hout⟩

private theorem exists_systematic_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V) :
    ∀ n : ℕ, ∀ 𝒯 : TestingDesign V,
      (∑ t ∈ 𝒯, t.length) = n →
      (∀ t ∈ 𝒯, t.items ≠ []) →
      𝒯.IsFeasible K →
      ∃ 𝒯₂ : TestingDesign V, 𝒯₂.IsFeasible K ∧ 𝒯₂.IsSystematic ∧ 𝒯₂.card ≤ 𝒯.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒯 hlen hne hfeas
    by_cases hsys : 𝒯.IsSystematic
    · exact ⟨𝒯, hfeas, hsys, le_rfl⟩
    · simp only [isSystematic_def, not_and_or, not_forall] at hsys
      rcases hsys with ⟨t, ht, hemp⟩ | ⟨t_l, htl, t', ht', hne_tt, u, hhead, hu_mem⟩
      · exact absurd (hne t ht) hemp
      · let 𝒯' : TestingDesign V := 𝒯.eraseExcept t_l u
        let 𝒯'' : TestingDesign V := 𝒯'.filter fun t ↦ t.items ≠ []
        have hfeas' : 𝒯'.IsFeasible K := (isFeasible_erase_head hK1 hKN hfeas htl hhead).1
        have hfeas'' : 𝒯''.IsFeasible K := isFeasible_filter_nonempty hK1 hKN hfeas'
        have hcard'' : 𝒯''.card ≤ 𝒯.card :=
          le_trans (Finset.card_filter_le _ _) (card_eraseExcept_le 𝒯 t_l u)
        have hne'' : ∀ t ∈ 𝒯'', t.items ≠ [] := fun t ht ↦ (Finset.mem_filter.mp ht).2
        let f : CascadedTest V → CascadedTest V := fun t ↦ if t = t_l then t else t.erase u
        have himg_le : ∀ s : Finset (CascadedTest V),
            ∑ t ∈ s.image f, t.length ≤ ∑ t ∈ s, (f t).length := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs =>
            rw [Finset.image_insert, Finset.sum_insert ha]
            by_cases hfa : f a ∈ s.image f
            · rw [Finset.insert_eq_of_mem hfa]
              exact le_trans ihs (Nat.le_add_left _ _)
            · rw [Finset.sum_insert hfa]
              exact Nat.add_le_add_left ihs _
        have hsub_le : ∑ t ∈ 𝒯'', t.length ≤ ∑ t ∈ 𝒯', t.length :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hstrict : ∑ t ∈ 𝒯, (f t).length < ∑ t ∈ 𝒯, t.length := by
          rw [← Finset.add_sum_erase 𝒯 (fun t ↦ (f t).length) ht',
            ← Finset.add_sum_erase 𝒯 (fun t ↦ t.length) ht']
          have hlt_t' : (f t').length < t'.length := by
            have hu_mem' : u ∈ t'.items := not_not.mp hu_mem
            dsimp only [f]
            split_ifs with heq
            · exact absurd heq.symm hne_tt
            · simp only [CascadedTest.length_def, CascadedTest.erase_def]
              rw [List.length_erase_of_mem hu_mem']
              have hpos : 0 < t'.items.length := List.length_pos_of_mem hu_mem'
              omega
          have hrest_le : ∑ t ∈ 𝒯.erase t', (f t).length ≤ ∑ t ∈ 𝒯.erase t', t.length := by
            apply Finset.sum_le_sum
            intro t _
            dsimp [f]
            split_ifs
            · exact le_rfl
            · exact List.length_erase_le
          exact Nat.add_lt_add_of_lt_of_le hlt_t' hrest_le
        have hlen_lt : (∑ t ∈ 𝒯'', t.length) < n := by
          rw [← hlen]
          exact lt_of_le_of_lt (le_trans hsub_le (himg_le 𝒯)) hstrict
        obtain ⟨𝒯₂, hfeas₂, hsys₂, hcard₂⟩ := ih _ hlen_lt 𝒯'' rfl hne'' hfeas''
        exact ⟨𝒯₂, hfeas₂, hsys₂, le_trans hcard₂ hcard''⟩

/-- **Theorem 2 (`thm2`, Appendix B)**: Given any `(V, K)`-feasible testing design `𝒯₁` (with
`1 ≤ K ≤ |V|`), there exists a `(V, K)`-feasible testing design `𝒯₂` in systematic form
satisfying `|𝒯₂| ≤ |𝒯₁|`. -/
theorem exists_isSystematic_isFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯₁ : TestingDesign V} {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V)
    (hfeas₁ : 𝒯₁.IsFeasible K) :
    ∃ 𝒯₂ : TestingDesign V, 𝒯₂.IsFeasible K ∧ 𝒯₂.IsSystematic ∧ 𝒯₂.card ≤ 𝒯₁.card := by
  let 𝒯₀ : TestingDesign V := 𝒯₁.filter fun t ↦ t.items ≠ []
  have hfeas₀ : 𝒯₀.IsFeasible K := isFeasible_filter_nonempty hK1 hKN hfeas₁
  have hne₀ : ∀ t ∈ 𝒯₀, t.items ≠ [] := fun t ht ↦ (Finset.mem_filter.mp ht).2
  obtain ⟨𝒯₂, hfeas₂, hsys₂, hcard₂⟩ :=
    exists_systematic_of_nonempty hK1 hKN _ 𝒯₀ rfl hne₀ hfeas₀
  exact ⟨𝒯₂, hfeas₂, hsys₂, le_trans hcard₂ (Finset.card_filter_le _ _)⟩

end TestingDesign

/-- **Example 5.1**: For `N = 4, K = 3`, both `𝒯₁ = {(0, 1, 2, 3), (2, 1, 3, 0), (3, 1, 2, 0)}`
and its systematic reduction `𝒯₂ = {(0, 1), (2, 1), (3, 1)}` are feasible, and `𝒯₂` is in
systematic form. -/
theorem example_5_1 :
    let 𝒯₁ : TestingDesign (Fin 4) :=
      {⟨[0, 1, 2, 3], by decide⟩, ⟨[2, 1, 3, 0], by decide⟩, ⟨[3, 1, 2, 0], by decide⟩}
    let 𝒯₂ : TestingDesign (Fin 4) :=
      {⟨[0, 1], by decide⟩, ⟨[2, 1], by decide⟩, ⟨[3, 1], by decide⟩}
    𝒯₁.IsFeasible 3 ∧ 𝒯₂.IsFeasible 3 ∧ 𝒯₂.IsSystematic := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [TestingDesign.isFeasible_iff_forall_card_eq _ (by decide) (by decide)]
    have hpow : ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)),
        ∀ v ∈ S, ∃ t ∈ ({⟨[0, 1, 2, 3], by decide⟩, ⟨[2, 1, 3, 0], by decide⟩,
          ⟨[3, 1, 2, 0], by decide⟩} : TestingDesign (Fin 4)), t.outcome S = some v := by
      decide
    intro S hS v hv
    exact hpow S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) v hv
  · rw [TestingDesign.isFeasible_iff_forall_card_eq _ (by decide) (by decide)]
    have hpow : ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)),
        ∀ v ∈ S, ∃ t ∈ ({⟨[0, 1], by decide⟩, ⟨[2, 1], by decide⟩,
          ⟨[3, 1], by decide⟩} : TestingDesign (Fin 4)), t.outcome S = some v := by
      decide
    intro S hS v hv
    exact hpow S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) v hv
  · rw [TestingDesign.isSystematic_def]
    simp only [CascadedTest.mem_iff_mem_items]
    decide

/-- **Corollary 1 (`cly1`)**: For `1 ≤ K ≤ N`, `optimalTests N K` is attained by a feasible
systematic testing design on `Fin N` and bounds every feasible systematic testing design on
`Fin N` from below. -/
theorem optimalTests_eq_min_systematic {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    (∃ 𝒯 : TestingDesign (Fin N), 𝒯.IsFeasible K ∧ 𝒯.IsSystematic ∧ 𝒯.card = optimalTests N K) ∧
      ∀ 𝒯 : TestingDesign (Fin N), 𝒯.IsFeasible K → 𝒯.IsSystematic → optimalTests N K ≤ 𝒯.card := by
  refine ⟨?_, fun 𝒯 hfeas _ ↦ optimalTests_le_card hKN hfeas⟩
  obtain ⟨𝒯₁, hfeas₁, hcard₁⟩ := exists_isFeasible_card_eq_optimalTests hKN
  obtain ⟨𝒯₂, hfeas₂, hsys₂, hcard₂⟩ :=
    𝒯₁.exists_isSystematic_isFeasible hK1 (by simpa using hKN) hfeas₁
  refine ⟨𝒯₂, hfeas₂, hsys₂, Nat.le_antisymm ?_ (optimalTests_le_card hKN hfeas₂)⟩
  exact hcard₁ ▸ hcard₂

end Papers.arxiv_2405_17917
