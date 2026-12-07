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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Data.Nat.Log

/-!
# Cascaded Group Testing: Lower Bounds on Optimal Testing Designs

Formalization of the non-adaptive lower bounds from Sections 5.1, 5.2, 6.2, and Appendix C of
Mirza, Karamchandani, and Balachandran, *Cascaded Group Testing* (`arXiv:2405.17917v2`), proved
under standard Lean axioms.

## Main declarations

- `TestingDesign.firstItems`, `TestingDesign.firstItems_def`, `TestingDesign.mem_firstItems_iff`,
  and `TestingDesign.card_firstItems_eq_of_isSystematic`: the set `L := {min(t) : t ∈ 𝒯}` of
  first items of a testing design `𝒯` and the identity `|L| = |𝒯|` for systematic designs.
- `TestingDesign.isFeasible_iff_firstCount_ge_of_isSystematic`: necessary and sufficient condition
  for a systematic testing design to be `(V, K)`-feasible (Theorem 3, Section 5.1 and Appendix C).
- `optimalTests_ge_mul_of_add_eq`: general lower bound `T(N, K) ≥ α * β` whenever `α + β = K + 1`
  and `N ≥ α * (β + 1) - 1` (Theorem 4, Section 5.2).
- `optimalTests_ge_half_mul_half`: quadratic lower bound `T(N, K) ≥ ⌊(K + 1) / 2⌋ * ⌈(K + 1) / 2⌉`
  (Corollary 2, Section 5.2).
- `lt_card_of_isFeasible_two_pow_two_pow_succ` and `optimalTests_gt_floor_log2_log2`: iterated
  Erdős–Szekeres lower bound `T(N, K) > ⌊log₂ log₂ (N - 1)⌋` for `K ≥ 3` (Claim 3, Section 6.2).

## Source correspondence

- Section 5.1 (`thm3`) and Appendix C (`Proof:Thm3`): `TestingDesign.firstItems`,
  `TestingDesign.card_firstItems_eq_of_isSystematic`,
  `TestingDesign.isFeasible_iff_firstCount_ge_of_isSystematic`.
- Section 5.2 (`Thm:LowerBound` and `Cor:LB`): `optimalTests_ge_mul_of_add_eq`,
  `optimalTests_ge_half_mul_half`.
- Section 6.2 (`erdos-szekeres`, Claim 3): `lt_card_of_isFeasible_two_pow_two_pow_succ`,
  `optimalTests_gt_floor_log2_log2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17917

/-! ### Theorem 3 (`thm3`, Section 5.1 and Appendix C): Systematic Feasibility Criterion -/

namespace TestingDesign

variable {V : Type*}

/-- The set `L := {min(t) : t ∈ 𝒯}` of first items of tests in `𝒯` (Theorem 3, Section 5.1). -/
@[expose]
def firstItems [DecidableEq V] (𝒯 : TestingDesign V) : Finset V :=
  𝒯.biUnion fun t ↦ t.head?.toFinset

theorem firstItems_def [DecidableEq V] (𝒯 : TestingDesign V) :
    𝒯.firstItems = 𝒯.biUnion fun t ↦ t.head?.toFinset :=
  rfl

@[simp]
theorem mem_firstItems_iff [DecidableEq V] (𝒯 : TestingDesign V) (u : V) :
    u ∈ 𝒯.firstItems ↔ ∃ t ∈ 𝒯, t.head? = some u := by
  simp [firstItems_def]

/-- In a systematic testing design `𝒯`, distinct tests have distinct first items, so
`|L| = |𝒯|` (Proof Sketch of Theorem 3, Section 5.1). -/
theorem card_firstItems_eq_of_isSystematic [DecidableEq V] {𝒯 : TestingDesign V}
    (hsys : 𝒯.IsSystematic) : 𝒯.firstItems.card = 𝒯.card := by
  rw [firstItems_def, Finset.card_biUnion]
  · have h1 : ∀ t ∈ 𝒯, (t.head?.toFinset).card = 1 := by
      intro t ht
      have hne : t.head? ≠ none := by
        rw [ne_eq, CascadedTest.head?_eq_none_iff]
        exact hsys.1 t ht
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
      simp [hu]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Option.mem_toFinset] at hu₁ hu₂
    exact hsys.2 t₁ ht₁ t₂ ht₂ hne u hu₁ (CascadedTest.mem_of_head?_eq_some hu₂)

private lemma exists_superset_card_eq_of_le [Fintype V] :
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
    · obtain ⟨B, hAB, hBcard⟩ := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hkV)
      have hB_lt : B.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, hBcard]
        exact hkV
      have hnonempty : (Finset.univ \ B).Nonempty := Finset.sdiff_nonempty.mpr fun huniv ↦
        Nat.not_lt_of_le (Finset.card_le_card huniv) hB_lt
      obtain ⟨x, hx⟩ := hnonempty
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      refine ⟨insert x B, Finset.Subset.trans hAB (Finset.subset_insert x B), ?_⟩
      rw [Finset.card_insert_of_notMem hxB, hBcard]

/-- **Theorem 3 (`thm3`, Section 5.1 and Appendix C)**: A testing design `𝒯` in systematic form
is `(V, K)`-feasible (with `1 ≤ K ≤ |V|`) if and only if for every nonempty subset `S ⊆ V \ L`
of cardinality at most `K` and every `v ∈ S`, `f_𝒯(S, v) ≥ K + 1 - |S|`. -/
theorem isFeasible_iff_firstCount_ge_of_isSystematic {V : Type*} [Fintype V] [DecidableEq V]
    (𝒯 : TestingDesign V) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card V)
    (hsys : 𝒯.IsSystematic) :
    𝒯.IsFeasible K ↔
      ∀ S : Finset V, S ⊆ Finset.univ \ 𝒯.firstItems → 1 ≤ S.card → S.card ≤ K →
        ∀ v ∈ S, K + 1 - S.card ≤ 𝒯.firstCount S v := by
  constructor
  · intro hfeas S hSsub hS1 hSK v hvS
    by_contra! hlt
    let ℐ : TestingDesign V := 𝒯.filter fun t ↦ t.outcome S = some v
    have hℐ_card : ℐ.card ≤ K - S.card := by
      have hfc : ℐ.card = 𝒯.firstCount S v := rfl
      omega
    let S₁ : Finset V := ℐ.biUnion fun t ↦ t.head?.toFinset
    have hS₁_sub_L : S₁ ⊆ 𝒯.firstItems := by
      intro x hx
      simp only [S₁, mem_firstItems_iff, Finset.mem_biUnion, Option.mem_toFinset] at hx ⊢
      rcases hx with ⟨t, htℐ, hu⟩
      exact ⟨t, (Finset.mem_filter.mp htℐ).1, hu⟩
    have hS₁_disj : Disjoint S₁ S := by
      rw [Finset.disjoint_left]
      intro x hx₁ hxS
      exact (Finset.mem_sdiff.mp (hSsub hxS)).2 (hS₁_sub_L hx₁)
    have hS₁_card : S₁.card ≤ ℐ.card := by
      calc
        S₁.card ≤ ∑ t ∈ ℐ, (t.head?.toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ ℐ, 1 := Finset.sum_le_sum fun t _ ↦ by cases t.head? <;> simp
        _ = ℐ.card := by simp
    have hunion_card : (S ∪ S₁).card ≤ K := by
      rw [Finset.card_union_of_disjoint hS₁_disj.symm]
      omega
    obtain ⟨𝒦, hsub𝒦, h𝒦_card⟩ := exists_superset_card_eq_of_le hunion_card hKN
    have hv𝒦 : v ∈ 𝒦 := hsub𝒦 (Finset.mem_union_left S₁ hvS)
    obtain ⟨t, ht𝒯, hout𝒦⟩ :=
      (𝒯.isFeasible_iff_forall_card_eq hK1 hKN).mp hfeas 𝒦 h𝒦_card v hv𝒦
    by_cases htℐ : t ∈ ℐ
    · have hne : t.head? ≠ none := by
        rw [ne_eq, CascadedTest.head?_eq_none_iff]
        exact hsys.1 t ht𝒯
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
      have huS₁ : u ∈ S₁ := Finset.mem_biUnion.mpr ⟨t, htℐ, Option.mem_toFinset.mpr hu⟩
      have hu𝒦 : u ∈ 𝒦 := hsub𝒦 (Finset.mem_union_right S huS₁)
      have hout_u : t.outcome 𝒦 = some u := CascadedTest.outcome_of_head?_eq_some hu hu𝒦
      have huv : u ≠ v := fun h ↦ by
        subst h
        exact (Finset.mem_sdiff.mp (hSsub hvS)).2 (hS₁_sub_L huS₁)
      exact huv (Option.some.inj (hout_u.symm.trans hout𝒦))
    · have houtS_ne : t.outcome S ≠ some v := fun h ↦ htℐ (Finset.mem_filter.mpr ⟨ht𝒯, h⟩)
      have hS_sub_𝒦 : S ⊆ 𝒦 := Finset.Subset.trans (Finset.subset_union_left) hsub𝒦
      exact houtS_ne (CascadedTest.outcome_eq_some_of_subset hS_sub_𝒦 hout𝒦 hvS)
  · intro hcond
    rw [𝒯.isFeasible_iff_forall_card_eq hK1 hKN]
    intro 𝒦 h𝒦 v hv𝒦
    let S₁ : Finset V := 𝒦 \ 𝒯.firstItems
    let S₂ : Finset V := 𝒦 ∩ 𝒯.firstItems
    by_cases hvL : v ∈ 𝒯.firstItems
    · obtain ⟨t, ht𝒯, hhead⟩ := (𝒯.mem_firstItems_iff v).mp hvL
      exact ⟨t, ht𝒯, CascadedTest.outcome_of_head?_eq_some hhead hv𝒦⟩
    · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hv𝒦, hvL⟩
      have hS₁_sub : S₁ ⊆ Finset.univ \ 𝒯.firstItems :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ 𝒦) subset_rfl
      have hS₁_1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨v, hvS₁⟩
      have hS₁_K : S₁.card ≤ K := h𝒦 ▸ Finset.card_le_card Finset.sdiff_subset
      have hsum_card : S₁.card + S₂.card = K := by
        simp [S₁, S₂, h𝒦]
      have hfc : S₂.card + 1 ≤ 𝒯.firstCount S₁ v := by
        have h1 := hcond S₁ hS₁_sub hS₁_1 hS₁_K v hvS₁
        omega
      let 𝒥 : TestingDesign V := 𝒯.filter fun t ↦ t.outcome S₁ = some v
      have h𝒥_sub : 𝒥 ⊆ 𝒯 := Finset.filter_subset _ 𝒯
      let S₃ : Finset V := 𝒥.biUnion fun t ↦ t.head?.toFinset
      have hS₃_card : S₃.card = 𝒥.card := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ t ∈ 𝒥, (t.head?.toFinset).card = 1 := by
            intro t ht
            have hne : t.head? ≠ none := by
              rw [ne_eq, CascadedTest.head?_eq_none_iff]
              exact hsys.1 t (h𝒥_sub ht)
            obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
            simp [hu]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        · intro t₁ ht₁ t₂ ht₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [Option.mem_toFinset] at hu₁ hu₂
          exact hsys.2 t₁ (h𝒥_sub ht₁) t₂ (h𝒥_sub ht₂) hne u hu₁
            (CascadedTest.mem_of_head?_eq_some hu₂)
      have hS₂_lt_S₃ : S₂.card < S₃.card := by
        rw [hS₃_card]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfc
      have hnot_sub : ¬ (S₃ ⊆ S₂) := fun hsub ↦
        Nat.not_lt_of_le (Finset.card_le_card hsub) hS₂_lt_S₃
      obtain ⟨u, huS₃, huS₂⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨tu, htu𝒥, hu_head⟩ := Finset.mem_biUnion.mp huS₃
      rw [Option.mem_toFinset] at hu_head
      obtain ⟨htu𝒯, htu_outS₁⟩ := Finset.mem_filter.mp htu𝒥
      refine ⟨tu, htu𝒯, ?_⟩
      rw [CascadedTest.outcome_eq_some_iff] at htu_outS₁ ⊢
      refine ⟨htu_outS₁.1, hv𝒦, fun x hxtu hx𝒦 hxv ↦ ?_⟩
      have hxS₁ : x ∈ S₁ := by
        refine Finset.mem_sdiff.mpr ⟨hx𝒦, fun hxL ↦ ?_⟩
        have hxS₂ : x ∈ S₂ := Finset.mem_inter.mpr ⟨hx𝒦, hxL⟩
        have hxu : x ≠ u := fun h ↦ huS₂ (h ▸ hxS₂)
        obtain ⟨tx, htx𝒯, hx_head⟩ := (𝒯.mem_firstItems_iff x).mp hxL
        have htx_ne_tu : tx ≠ tu := fun h ↦
          hxu (Option.some.inj ((h ▸ hx_head).symm.trans hu_head))
        exact hsys.2 tx htx𝒯 tu htu𝒯 htx_ne_tu x hx_head hxtu
      exact htu_outS₁.2.2 x hxtu hxS₁ hxv

end TestingDesign

/-! ### Theorem 4 (`Thm:LowerBound`) and Corollary 2 (`Cor:LB`, Section 5.2) -/

/-- **Theorem 4 (`Thm:LowerBound`, Section 5.2)**: For `1 ≤ K ≤ N` and `α, β ∈ ℕ` with
`α + β = K + 1`, if `N ≥ α * (β + 1) - 1`, then `T(N, K) ≥ α * β`. -/
theorem optimalTests_ge_mul_of_add_eq {N K α β : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (hab : α + β = K + 1) (hN : α * (β + 1) - 1 ≤ N) :
    α * β ≤ optimalTests N K := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · simp
  have hαK : α ≤ K := by omega
  obtain ⟨𝒯, hfeas, hsys, hcard⟩ := (optimalTests_eq_min_systematic hK1 hKN).1
  rw [← hcard]
  by_cases hcase : α ≤ N - 𝒯.card
  · have hL_card : 𝒯.firstItems.card = 𝒯.card := 𝒯.card_firstItems_eq_of_isSystematic hsys
    have hrem : α ≤ (Finset.univ \ 𝒯.firstItems).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hL_card]
      exact hcase
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem
    have hKN' : K ≤ Fintype.card (Fin N) := by simpa using hKN
    have hS1 : 1 ≤ S.card := hScard ▸ hα
    have hSK : S.card ≤ K := hScard ▸ hαK
    have hfc := (𝒯.isFeasible_iff_firstCount_ge_of_isSystematic hK1 hKN' hsys).mp hfeas
      S hSsub hS1 hSK
    calc
      α * β = ∑ _v ∈ S, β := by simp [hScard]
      _ ≤ ∑ v ∈ S, 𝒯.firstCount S v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hv' := hfc v hv
        omega
      _ ≤ 𝒯.card := 𝒯.sum_firstCount_le S
  · have hpos : 1 ≤ α * (β + 1) := Nat.mul_pos hα (Nat.succ_pos β)
    have hmul : α * (β + 1) = α * β + α := by ring
    omega

/-- **Corollary 2 (`Cor:LB`, Section 5.2)**: For `1 ≤ K ≤ N`, if
`N ≥ ⌊(K + 1) / 2⌋ * (⌈(K + 1) / 2⌉ + 1) - 1`, then
`T(N, K) ≥ ⌊(K + 1) / 2⌋ * ⌈(K + 1) / 2⌉`. -/
theorem optimalTests_ge_half_mul_half {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (hN : ((K + 1) / 2) * ((K + 2) / 2 + 1) - 1 ≤ N) :
    ((K + 1) / 2) * ((K + 2) / 2) ≤ optimalTests N K :=
  optimalTests_ge_mul_of_add_eq hK1 hKN (by omega) hN

/-! ### Claim 3 (`erdos-szekeres`, Section 6.2): Iterated Erdős–Szekeres Lower Bound -/

private def IsMonotoneInTest {N m : ℕ} (t : CascadedTest (Fin N)) (φ : Fin m ↪o Fin N) : Prop :=
  (∀ a b : Fin m, a < b → t.Precedes (φ a) (φ b)) ∨
    (∀ a b : Fin m, a < b → t.Precedes (φ b) (φ a))

private lemma isMonotoneInTest_comp {N k m : ℕ} {t : CascadedTest (Fin N)}
    {φ : Fin m ↪o Fin N} (h : IsMonotoneInTest t φ) (g : Fin k ↪o Fin m) :
    IsMonotoneInTest t (g.trans φ) :=
  h.imp (fun hinc a b hab ↦ hinc (g a) (g b) (g.strictMono hab))
    (fun hdec a b hab ↦ hdec (g a) (g b) (g.strictMono hab))

private lemma idxOf_inj_of_nodup {V : Type*} [DecidableEq V] {l : List V} (hnd : l.Nodup)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (heq : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      by_cases hay : a = y
      · exact hay
      · simp [List.idxOf_cons_ne _ hay] at heq
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      by_cases hay : a = y
      · subst hay
        simp [List.idxOf_cons_ne _ hax] at heq
      · have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        simp only [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay] at heq
        exact ih hnd.2 hx' hy' (Nat.succ.inj heq)

private lemma exists_orderEmb_isMonotoneInTest_of_full {N n : ℕ}
    {t : CascadedTest (Fin N)} (hfull : ∀ x : Fin N, x ∈ t) (φ : Fin (n ^ 2 + 1) ↪o Fin N) :
    ∃ g : Fin (n + 1) ↪o Fin (n ^ 2 + 1), IsMonotoneInTest t (g.trans φ) := by
  let pos : Fin (n ^ 2 + 1) → ℕ := fun i ↦ t.items.idxOf (φ i)
  have hpos_inj : Function.Injective pos := by
    intro i j hij
    exact φ.injective (idxOf_inj_of_nodup t.nodup (hfull (φ i)) (hfull (φ j)) hij)
  rcases exists_strictMono_or_strictAnti_succ_of_sq_le_of_injective
      (le_rfl : n ^ 2 + 1 ≤ n ^ 2 + 1) hpos_inj with ⟨g, hg⟩ | ⟨h, hh⟩
  · refine ⟨g, Or.inl fun a b hab ↦ ?_⟩
    exact ⟨hfull (φ (g a)), hfull (φ (g b)), hg hab⟩
  · refine ⟨h, Or.inr fun a b hab ↦ ?_⟩
    exact ⟨hfull (φ (h b)), hfull (φ (h a)), hh hab⟩

private lemma exists_orderEmb_forall_isMonotoneInTest {N : ℕ}
    (L : List (CascadedTest (Fin N))) (hfull : ∀ t ∈ L, ∀ x : Fin N, x ∈ t) :
    ∀ (k : ℕ) (φ : Fin (2 ^ (2 ^ (k + L.length)) + 1) ↪o Fin N),
      ∃ g : Fin (2 ^ (2 ^ k) + 1) ↪o Fin (2 ^ (2 ^ (k + L.length)) + 1),
        ∀ t ∈ L, IsMonotoneInTest t (g.trans φ) := by
  induction L with
  | nil =>
    intro k _
    exact ⟨RelEmbedding.refl _, fun _ ht ↦ by simp at ht⟩
  | cons t L' ih =>
    intro k φ
    have hfull_t : ∀ x : Fin N, x ∈ t := hfull t (List.mem_cons_self ..)
    have hfull_L' : ∀ t' ∈ L', ∀ x : Fin N, x ∈ t' :=
      fun t' ht' ↦ hfull t' (List.mem_cons_of_mem t ht')
    let n : ℕ := 2 ^ (2 ^ (k + L'.length))
    have h_eq : n ^ 2 + 1 = 2 ^ (2 ^ (k + (t :: L').length)) + 1 := by
      dsimp [n]
      have hexp : 2 ^ (k + (L'.length + 1)) = 2 ^ (k + L'.length) + 2 ^ (k + L'.length) := by
        rw [← Nat.add_assoc, pow_succ, mul_two]
      rw [hexp, pow_add, sq, pow_add]
    let e : Fin (n ^ 2 + 1) ↪o Fin (2 ^ (2 ^ (k + (t :: L').length)) + 1) :=
      (Fin.castOrderIso h_eq).toOrderEmbedding
    obtain ⟨g₁, hg₁⟩ := exists_orderEmb_isMonotoneInTest_of_full hfull_t (e.trans φ)
    obtain ⟨g₂, hg₂⟩ := ih hfull_L' k (g₁.trans (e.trans φ))
    refine ⟨g₂.trans (g₁.trans e), ?_⟩
    intro t' ht'
    have hcomp : (g₂.trans (g₁.trans e)).trans φ = g₂.trans (g₁.trans (e.trans φ)) :=
      RelEmbedding.ext fun _ ↦ rfl
    rw [hcomp]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact isMonotoneInTest_comp hg₁ g₂
    · exact hg₂ t' ht'

/-- **Claim 3 (`erdos-szekeres`, Section 6.2, base case)**: Any `(2^(2^r) + 1, 3)`-feasible testing
design `𝒯` must have strictly more than `r` tests. -/
theorem lt_card_of_isFeasible_two_pow_two_pow_succ {r : ℕ}
    {𝒯 : TestingDesign (Fin (2 ^ (2 ^ r) + 1))} (hfeas : 𝒯.IsFeasible 3) :
    r < 𝒯.card := by
  have h1_pow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2_pow : 2 ≤ 2 ^ (2 ^ r) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide) h1_pow
  have h3N : 3 ≤ 2 ^ (2 ^ r) + 1 := by omega
  obtain ⟨hfeas', hcard'⟩ := 𝒯.isFeasible_extendToFinPerm (by decide) h3N hfeas
  suffices hlt : r < 𝒯.extendToFinPerm.card from lt_of_lt_of_le hlt hcard'
  by_contra! hle
  let L : List (CascadedTest (Fin (2 ^ (2 ^ r) + 1))) := 𝒯.extendToFinPerm.toList
  have hL_len : L.length = 𝒯.extendToFinPerm.card := Finset.length_toList _
  have hfull : ∀ t ∈ L, ∀ x : Fin (2 ^ (2 ^ r) + 1), x ∈ t := by
    intro t ht x
    rw [Finset.mem_toList, TestingDesign.extendToFinPerm_def, Finset.mem_image] at ht
    obtain ⟨t₀, _, rfl⟩ := ht
    exact CascadedTest.mem_extendToFinPerm t₀ x
  let k : ℕ := r - L.length
  have hkr : k + L.length = r := Nat.sub_add_cancel (hL_len ▸ hle)
  let φ₀ : Fin (2 ^ (2 ^ (k + L.length)) + 1) ↪o Fin (2 ^ (2 ^ r) + 1) :=
    (Fin.castOrderIso (by rw [hkr])).toOrderEmbedding
  obtain ⟨g, hg⟩ := exists_orderEmb_forall_isMonotoneInTest L hfull k φ₀
  have h3k : 3 ≤ 2 ^ (2 ^ k) + 1 := by
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hk2 : 2 ≤ 2 ^ (2 ^ k) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) hk1
    omega
  let cast3 : Fin 3 ↪o Fin (2 ^ (2 ^ k) + 1) :=
    OrderEmbedding.ofStrictMono (Fin.castLE h3k) fun _ _ h ↦ h
  let ψ : Fin 3 ↪o Fin (2 ^ (2 ^ r) + 1) :=
    cast3.trans (g.trans φ₀)
  have hmono : ∀ t ∈ 𝒯.extendToFinPerm, IsMonotoneInTest t ψ := by
    intro t ht
    have htL : t ∈ L := Finset.mem_toList.mpr ht
    have hcomp : ψ = cast3.trans (g.trans φ₀) := rfl
    rw [hcomp]
    exact isMonotoneInTest_comp (hg t htL) cast3
  let S : Finset (Fin (2 ^ (2 ^ r) + 1)) := {ψ 0, ψ 1, ψ 2}
  have h01 : ψ 0 ≠ ψ 1 := (ψ.strictMono (by decide : (0 : Fin 3) < 1)).ne
  have h02 : ψ 0 ≠ ψ 2 := (ψ.strictMono (by decide : (0 : Fin 3) < 2)).ne
  have h12 : ψ 1 ≠ ψ 2 := (ψ.strictMono (by decide : (1 : Fin 3) < 2)).ne
  have hScard : S.card = 3 := by
    simp [S, h01, h02, h12]
  have hvS : ψ 1 ∈ S := by simp [S]
  have h3N' : 3 ≤ Fintype.card (Fin (2 ^ (2 ^ r) + 1)) := by simpa using h3N
  obtain ⟨t, ht, hout⟩ :=
    (𝒯.extendToFinPerm.isFeasible_iff_forall_card_eq (by decide) h3N').mp hfeas' S hScard (ψ 1) hvS
  rw [CascadedTest.outcome_eq_some_iff] at hout
  have hprec0 : t.Precedes (ψ 1) (ψ 0) :=
    hout.2.2 (ψ 0) (hfull t (Finset.mem_toList.mpr ht) _) (by simp [S]) h01
  have hprec2 : t.Precedes (ψ 1) (ψ 2) :=
    hout.2.2 (ψ 2) (hfull t (Finset.mem_toList.mpr ht) _) (by simp [S]) h12.symm
  rcases hmono t ht with hinc | hdec
  · exact CascadedTest.precedes_asymm hprec0 (hinc 0 1 (by decide))
  · exact CascadedTest.precedes_asymm hprec2 (hdec 1 2 (by decide))

/-- **Claim 3 (`erdos-szekeres`, Section 6.2)**: For `3 ≤ K ≤ N`,
`T(N, K) > ⌊log₂ log₂ (N - 1)⌋`. -/
theorem optimalTests_gt_floor_log2_log2 {N K : ℕ} (hK : 3 ≤ K) (hKN : K ≤ N) :
    Int.floor (Real.logb 2 (Real.logb 2 ((N : ℝ) - 1))) < (optimalTests N K : ℤ) := by
  have h3N : 3 ≤ N := le_trans hK hKN
  have hopt_pos : 0 < (optimalTests N K : ℤ) := by
    have h33 : 3 ≤ 2 ^ (2 ^ 0) + 1 := by decide
    obtain ⟨𝒯, hfeas, hcard⟩ := exists_isFeasible_card_eq_optimalTests h33
    have hlt0 : 0 < optimalTests (2 ^ (2 ^ 0) + 1) 3 :=
      hcard ▸ lt_card_of_isFeasible_two_pow_two_pow_succ hfeas
    have hle : optimalTests (2 ^ (2 ^ 0) + 1) 3 ≤ optimalTests N K :=
      le_trans (optimalTests_mono_left h33 h3N) (optimalTests_mono_right hK hKN)
    exact_mod_cast lt_of_lt_of_le hlt0 hle
  set x : ℝ := Real.logb 2 (Real.logb 2 ((N : ℝ) - 1))
  by_cases hneg : Int.floor x < 0
  · exact lt_trans hneg hopt_pos
  · push Not at hneg
    let r : ℕ := (Int.floor x).toNat
    have hr_eq : (r : ℤ) = Int.floor x := Int.toNat_of_nonneg hneg
    have hrx : (r : ℝ) ≤ x := by
      have hfl : ((Int.floor x : ℤ) : ℝ) ≤ x := Int.floor_le x
      rw [← hr_eq] at hfl
      simpa using hfl
    have h2N : (2 : ℝ) ≤ (N : ℝ) - 1 := by
      have h3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3N
      linarith
    have h1_log : (1 : ℝ) ≤ Real.logb 2 ((N : ℝ) - 1) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((N : ℝ) - 1) :=
          (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h2N
    have hpow1 : ((2 ^ r : ℕ) : ℝ) ≤ Real.logb 2 ((N : ℝ) - 1) := by
      have h1 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hrx
      rw [Real.rpow_natCast] at h1
      exact_mod_cast h1
    have hpow2 : ((2 ^ (2 ^ r) : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
      have h2 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hpow1
      rw [Real.rpow_natCast] at h2
      exact_mod_cast h2
    have hN1_le : 2 ^ (2 ^ r) + 1 ≤ N := by
      have hR : ((2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast hR
    have h3N1 : 3 ≤ 2 ^ (2 ^ r) + 1 := by
      have hk1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hk2 : 2 ≤ 2 ^ (2 ^ r) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide) hk1
      omega
    obtain ⟨𝒯, hfeas, hcard⟩ := exists_isFeasible_card_eq_optimalTests h3N1
    have hlt_r : r < optimalTests (2 ^ (2 ^ r) + 1) 3 :=
      hcard ▸ lt_card_of_isFeasible_two_pow_two_pow_succ hfeas
    have hle_opt : optimalTests (2 ^ (2 ^ r) + 1) 3 ≤ optimalTests N K :=
      le_trans (optimalTests_mono_left h3N1 hN1_le) (optimalTests_mono_right hK hKN)
    have hlt_final : r < optimalTests N K := lt_of_lt_of_le hlt_r hle_opt
    rw [← hr_eq]
    exact_mod_cast hlt_final

end Papers.arxiv_2405_17917
